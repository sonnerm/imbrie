import imbrie.QUO2bSlice
import imbrie.QUGCaRoot
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPDRARow
import imbrie.QPRLKey
import imbrie.QPDRA2Ext

/-! # QUO2bRun · P6 at the births of the local history, in the form the weighted root lemma consumes

Round of 2026-12-07 20:00, item 2, row `QUO2b`. Log: `QU_O2B_log.md`. Matrix level `QUO2bAlign.lean`,
controlled level `QUO2bSlice.lean`.

* `Kb` (the birth matrix `K_B` of a birth of the local run at `x`, on `QUDRBirth.zL`), `refB` (the run's
  own rotation `sRot` of that birth at `x`: `refOf x` of `handoff_DRO2.md`).
* `SlicesOnGuard` (**named hypothesis**): every slice of `K_B` is one of the slices the rule's gap test
  reads (contexts `ctxOut` of `S ∖ B`); true when `K_B` acts inside its guard.
* **`endpoint_tested`**: at `x ∈ Dr`, a birth of the local history whose box lies in `Q` (gaps `≥ 2 g_B`
  at `x`, `QUGCaGate.slice_gaps_Dr`; `g_B > 0` from `Dr`'s `GapOK`), a canonical rule, `SlicesOnGuard`:
  for every Hermitian `K'`, `‖rotAc (clip B) (refOf x) K' − refOf x‖ ≤ 2 √N ‖K' − K_B(x)‖ / g_B(x)`,
  `N = 2^{|clip B|}`.
* `endpoint_tested_rho`: the same as `dist ≤ rho S (2 √N θ) x y` under the relative modulus
  `‖K' − K_B(x)‖ ≤ g_B(x) · rho S θ x y` (**named hypothesis**: DR's `‖∂K_B‖/g_B` for the aligned run).
* `tested_iff` (`Tested` does not depend on the point), `mem_bix`.
* **`hend_row`**: the endpoint hypothesis `hend` of `QUGCaRoot.pairLip_of_collapse` with `rd = Tested`
  (the read set of `RingInertΦStmt`), for a comparison frame `π` given by the aligned provider
  (`π x y b = rotAc … (refOf x) (K^al_b(x; y))`, `π x x b = refOf x`).
* **`pairLip_Fe_aligned`**: the row's `PairLip` of `Fe` on `Dr''` (route A, inertness) at the rate
  `β c + Σ_b Jb_b · 2 √N_b θ_b c`, from QUO2a's statements (`hgy`, `hgx`, `hfro`, `hsens`,
  `RingInertΦStmt`) and the aligned-run hypotheses of `hend_row`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical Matrix.Norms.L2Operator
open Matrix
open MBL ImbrieModel PX.RS QPRun QPT1Def

namespace QUO2b
open QPT1Price QPRLT1 QPDRA QPRLK QPDRA2

/-! ## 1. One tested birth of the local run -/

section Birth
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (k : ℕ)
  (q : PP.Iv × PP.Iv × PP.Iv)

/-- The birth matrix `K_B` of the birth `q = (C, B, S)` of clock `k` of the local run at `x` (on the
post-pass state `QUDRBirth.zL`). -/
abbrev Kb (x : coords e → ℝ) : Op L :=
  birthOp (F.Pr γ (ofBox e x)) (QUDRBirth.zL F par' γ L e r k x) q.1 q.2.1

/-- The run's own rotation of that birth at `x` (`I1OpStep.sRot` with the family's rule): the
reference frame `refOf x` of `handoff_DRO2.md`. -/
abbrev refB (x : coords e → ℝ) : unitaryGroup (Config L) ℂ :=
  I1OpStep.sRot (F.Pr γ (ofBox e x)) (F.D L) (QUDRBirth.zL F par' γ L e r k x) q.1 q.2.1

/-- **Named hypothesis: the birth matrix is read on its guard.** Every slice of `K_B` (at every
context outside `B`) is one of the slices that the rule's gap test reads (`ctxOut` of a configuration
of `S ∖ B`, `QUDRBirth.birthSlice`). True when `K_B` acts inside its guard `S` (then the slice depends
on the context only through `S ∖ B`); this is a support fact of the run, not proved here. -/
def SlicesOnGuard (x : coords e → ℝ) : Prop :=
  ∀ e' : BHFibers.Outside (clip L q.2.1), ∃ y : I1FEmb.Cfg (clip L q.2.2 \ clip L q.2.1),
    BHFibers.slice (clip L q.2.1) (Kb F par' γ L e r k q x) e' =
      QUDRBirth.birthSlice F par' γ L e r k q y x

variable {F par' γ L e r k q}

/-- **P6 at a tested birth of the local history.** At a point `x` of `Dr`, for a birth of the local
history whose box lies in `Q` (tested, so `Dr` gives gaps `≥ 2 g_B` at `x`,
`QUGCaGate.slice_gaps_Dr`), with a canonical rule (`Dfull` at `F3`) and the birth matrix read on its
guard: for every Hermitian `K'` (the birth matrix of the aligned run at the moved point),
`‖rotAc (clip B) (refOf x) K' − refOf x‖ ≤ 2 √N ‖K' − K_B(x)‖ / g_B(x)`, `N = 2^{|clip B|}`.
And `rotAc (clip B) (refOf x) K_B(x) = refOf x` exactly (`rotAc_rule`). -/
theorem endpoint_tested {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r)
    (hq : q ∈ I1OpRun.birthsAt (decH r.1) k) (hB : (clip L q.2.1).Nonempty) (hε : 0 ≤ (F.P γ).ε)
    (hbox : (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (QUDRBirth.zL F par' γ L e r k x).st.k
      q.2.2).sites ⊆ resBox e)
    (hD : QPGauge.Canon (F.D L)) (hctx : SlicesOnGuard F par' γ L e r k q x)
    (K' : Op L) (hK' : K'.IsHermitian) :
    ‖(rotAc (clip L q.2.1) (refB F par' γ L e r k q x) K').val - (refB F par' γ L e r k q x).val‖ ≤
      2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L q.2.1))) *
        ‖K' - Kb F par' γ L e r k q x‖ / QUGCaGate.gL F par' γ L e r k q x := by
  have hg : 0 < QUGCaGate.gL F par' γ L e r k q x := (QUDRBirth.gapOK_of_Dr hx hq hbox).1
  have hslice : ∀ e' : BHFibers.Outside (clip L q.2.1),
      ∃ hA : (BHFibers.slice (clip L q.2.1) (Kb F par' γ L e r k q x) e').IsHermitian,
        ∀ c c', c ≠ c' → 2 * QUGCaGate.gL F par' γ L e r k q x ≤
          |hA.eigenvalues c - hA.eigenvalues c'| := by
    intro e'
    obtain ⟨y, hy⟩ := hctx e'
    obtain ⟨hA, hgap⟩ := (QUGCaGate.slice_gaps_Dr hx hq hB hε y).1 hbox
    rw [hy]
    exact ⟨hA, hgap⟩
  choose hK hgap using hslice
  exact endpoint_ctrl (fun e' => (F.D L).U (clip L q.2.1)
      (BHFibers.slice (clip L q.2.1) (Kb F par' γ L e r k q x) e')) hK
    (fun e' => hD _ _ (hK e')) (fun e' => hK'.submatrix _) hg hgap

/-- The metric on frames (`L²` operator norm, subtype of the matrices). -/
theorem dist_unitary (u v : unitaryGroup (Config L) ℂ) : dist u v = ‖u.val - v.val‖ := by
  rw [Subtype.dist_eq, dist_eq_norm]

theorem rho_smul {κ : Type*} (S : Finset κ) (t : ℝ) (θ : κ → ℝ) (x y : κ → ℝ) :
    QPDRA2.rho S (fun c => t * θ c) x y = t * QPDRA2.rho S θ x y := by
  unfold QPDRA2.rho
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **The endpoint bound at a tested birth, in the form of `QUGCaRoot`'s `hend`.** The named
hypothesis `hrel` is the relative modulus of the moved birth matrix with respect to the gap at the
base point, `‖K' − K_B(x)‖ ≤ g_B(x) · Σ_{c∈S} θ_c |x_c − y_c|` (DR's `‖∂K_B‖/g_B` along coordinate
lines). Conclusion: `dist ≤ Σ_{c∈S} 2√N θ_c |x_c − y_c|`. -/
theorem endpoint_tested_rho {x y : coords e → ℝ} {S : Finset (coords e)} {θ : coords e → ℝ}
    (hx : x ∈ Dr F par' γ L e r) (hq : q ∈ I1OpRun.birthsAt (decH r.1) k)
    (hB : (clip L q.2.1).Nonempty) (hε : 0 ≤ (F.P γ).ε)
    (hbox : (I1WRun.boxS F.bp (F.Pr γ (ofBox e x)) 0 L (QUDRBirth.zL F par' γ L e r k x).st.k
      q.2.2).sites ⊆ resBox e)
    (hD : QPGauge.Canon (F.D L)) (hctx : SlicesOnGuard F par' γ L e r k q x)
    (K' : Op L) (hK' : K'.IsHermitian)
    (hrel : ‖K' - Kb F par' γ L e r k q x‖ ≤
      QUGCaGate.gL F par' γ L e r k q x * QPDRA2.rho S θ x y) :
    dist (rotAc (clip L q.2.1) (refB F par' γ L e r k q x) K') (refB F par' γ L e r k q x) ≤
      QPDRA2.rho S (fun c => 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L q.2.1))) * θ c)
        x y := by
  have hg : 0 < QUGCaGate.gL F par' γ L e r k q x := (QUDRBirth.gapOK_of_Dr hx hq hbox).1
  rw [dist_unitary, rho_smul]
  refine (endpoint_tested hx hq hB hε hbox hD hctx K' hK').trans ?_
  rw [div_le_iff₀ hg]
  calc 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L q.2.1))) * ‖K' - Kb F par' γ L e r k q x‖
      ≤ 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L q.2.1))) *
          (QUGCaGate.gL F par' γ L e r k q x * QPDRA2.rho S θ x y) := by
        gcongr
    _ = _ := by ring

end Birth

/-! ## 2. The tested births of a row, in the root lemma's form -/

section Row
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''}

/-- `Tested` does not depend on the point (the box `Q_B` reads only the scale `a`). -/
theorem tested_iff (b : QUGCaRoot.Bix) (x y : coords e → ℝ) :
    QUGCaRoot.Tested F par' γ L e r b x ↔ QUGCaRoot.Tested F par' γ L e r b y := by
  unfold QUGCaRoot.Tested
  rw [QUDRBirth.zL_k, QUDRBirth.zL_k]
  have h : ∀ ω, I1WRun.boxS F.bp (F.Pr γ ω) 0 L (b.1 + 1) b.2.2.2 =
      I1WRun.boxS F.bp (F.P γ) 0 L (b.1 + 1) b.2.2.2 := fun _ => rfl
  rw [h, h]

theorem mem_bix {b : QUGCaRoot.Bix} (hb : b ∈ QUGCaRoot.bix F e r) :
    b.2 ∈ I1OpRun.birthsAt (decH r.1.1) b.1 := by
  unfold QUGCaRoot.bix at hb
  simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset] at hb
  obtain ⟨k, _, q, hq, rfl⟩ := hb
  exact hq

/-- **The endpoint bound at the tested births of a row**: `hend` of
`QUGCaRoot.pairLip_of_collapse` with `rd = Tested` (the read set of `RingInertΦStmt`), for a
comparison frame `π` built from the aligned provider: `π x y b = rotAc (clip B) (refOf x) (K^al_b(x; y))`
(the aligned run's birth matrix at `y`, frames aligned to `x`) and `π x x b = refOf x` (P3a). Named
hypotheses: Hermiticity of the aligned birth matrices, `SlicesOnGuard`, and the relative modulus
`hrel` (DR's `‖∂K_B‖/g_B`). Weights `2 √N_b θ_b`, `N_b = 2^{|clip B|}`. -/
theorem hend_row {A : coords e → Set ℝ} {S : Finset (coords e)} (hD : QPGauge.Canon (F.D L))
    (hε : 0 ≤ (F.P γ).ε)
    (π : (coords e → ℝ) → (coords e → ℝ) → QUGCaRoot.Bix → unitaryGroup (Config L) ℂ)
    (Kal : (coords e → ℝ) → (coords e → ℝ) → QUGCaRoot.Bix → Op L)
    (θ : QUGCaRoot.Bix → coords e → ℝ)
    (hπy : ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUGCaRoot.bix F e r,
      π x y b = rotAc (clip L b.2.2.1) (refB F par' γ L e r.1 b.1 b.2 x) (Kal x y b))
    (hπx : ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUGCaRoot.bix F e r,
      π x x b = refB F par' γ L e r.1 b.1 b.2 x)
    (hherm : ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      ∀ b ∈ QUGCaRoot.bix F e r, (Kal x y b).IsHermitian)
    (hB : ∀ b ∈ QUGCaRoot.bix F e r, (clip L b.2.2.1).Nonempty)
    (hctx : ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUGCaRoot.bix F e r,
      SlicesOnGuard F par' γ L e r.1 b.1 b.2 x)
    (hrel : ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, Rel A S x y →
      ∀ b ∈ QUGCaRoot.bix F e r, QUGCaRoot.Tested F par' γ L e r b y →
        ‖Kal x y b - Kb F par' γ L e r.1 b.1 b.2 x‖ ≤
          QUGCaGate.gL F par' γ L e r.1 b.1 b.2 x * QPDRA2.rho S (θ b) x y) :
    ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, Rel A S x y →
      ∀ b ∈ QUGCaRoot.bix F e r, QUGCaRoot.Tested F par' γ L e r b y →
        dist (π x y b) (π x x b) ≤
          QPDRA2.rho S (fun c => 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) *
            θ b c) x y := by
  intro x hx y hy hr b hb ht
  rw [hπy x hx y hy b hb, hπx x hx b hb]
  have htx : QUGCaRoot.Tested F par' γ L e r b x := (tested_iff b x y).2 ht
  exact endpoint_tested_rho hx.1 (mem_bix hb) (hB b hb) hε htx hD (hctx x hx b hb) _
    (hherm x hx y hy b hb) (hrel x hx y hy hr b hb ht)

/-- **The row's pair bound through the aligned frames** (route A of `QU_GCA_log.md`: the frozen-frame
row value does not read the ring births' frames, `QUGCaRoot.RingInertΦStmt`). From QUO2a's
statements (based gauge `hgy`, `hgx`; frozen-frame bound `hfro`; sensitivity `hsens` with per-birth
weights `Jb`) and the aligned-run hypotheses of `hend_row`: `PairLip` of `Fe` on `Dr''` at the rate
`β c + Σ_b Jb b · 2 √N_b θ_b c`. -/
theorem pairLip_Fe_aligned {S : Finset (coords e)} {β : coords e → ℝ}
    (hD : QPGauge.Canon (F.D L)) (hε : 0 ≤ (F.P γ).ε)
    (Φ : (coords e → ℝ) → (QUGCaRoot.Bix → unitaryGroup (Config L) ℂ) → ℝ)
    (π : (coords e → ℝ) → (coords e → ℝ) → QUGCaRoot.Bix → unitaryGroup (Config L) ℂ)
    (Kal : (coords e → ℝ) → (coords e → ℝ) → QUGCaRoot.Bix → Op L)
    (θ : QUGCaRoot.Bix → coords e → ℝ) (Jb : QUGCaRoot.Bix → ℝ)
    (hJb : ∀ b ∈ QUGCaRoot.bix F e r, 0 ≤ Jb b)
    (hθ : ∀ b ∈ QUGCaRoot.bix F e r, ∀ c ∈ S, 0 ≤ θ b c)
    (hgy : ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y → QUT1Ref.Fe F par' γ L e r.1 y = Φ y (π x y))
    (hgx : ∀ x ∈ Dr'' F par' γ L e n r, QUT1Ref.Fe F par' γ L e r.1 x = Φ x (π x x))
    (hfro : ∀ p : QUGCaRoot.Bix → unitaryGroup (Config L) ℂ,
      PairLip (Ar (F.n γ).τ0 e r.1) S β (Dr'' F par' γ L e n r) (fun z => Φ z p))
    (hsens : ∀ y ∈ Dr'' F par' γ L e n r, ∀ p p' : QUGCaRoot.Bix → unitaryGroup (Config L) ℂ,
      |Φ y p - Φ y p'| ≤ ∑ b ∈ QUGCaRoot.bix F e r, Jb b * dist (p b) (p' b))
    (hinert : QUGCaRoot.RingInertΦStmt F par' γ L e n r Φ)
    (hπy : ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUGCaRoot.bix F e r,
      π x y b = rotAc (clip L b.2.2.1) (refB F par' γ L e r.1 b.1 b.2 x) (Kal x y b))
    (hπx : ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUGCaRoot.bix F e r,
      π x x b = refB F par' γ L e r.1 b.1 b.2 x)
    (hherm : ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      ∀ b ∈ QUGCaRoot.bix F e r, (Kal x y b).IsHermitian)
    (hB : ∀ b ∈ QUGCaRoot.bix F e r, (clip L b.2.2.1).Nonempty)
    (hctx : ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUGCaRoot.bix F e r,
      SlicesOnGuard F par' γ L e r.1 b.1 b.2 x)
    (hrel : ∀ x ∈ Dr'' F par' γ L e n r, ∀ y ∈ Dr'' F par' γ L e n r,
      Rel (Ar (F.n γ).τ0 e r.1) S x y →
      ∀ b ∈ QUGCaRoot.bix F e r, QUGCaRoot.Tested F par' γ L e r b y →
        ‖Kal x y b - Kb F par' γ L e r.1 b.1 b.2 x‖ ≤
          QUGCaGate.gL F par' γ L e r.1 b.1 b.2 x * QPDRA2.rho S (θ b) x y) :
    PairLip (Ar (F.n γ).τ0 e r.1) S
      (fun c => β c + ∑ b ∈ QUGCaRoot.bix F e r,
        Jb b * (2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ b c))
      (Dr'' F par' γ L e n r) (QUT1Ref.Fe F par' γ L e r.1) :=
  QUGCaRoot.pairLip_of_collapse (QUGCaRoot.bix F e r) Φ π (QUGCaRoot.Tested F par' γ L e r) Jb
    (fun b c => 2 * Real.sqrt (Fintype.card (BHFibers.Inside (clip L b.2.2.1))) * θ b c) hJb
    (fun b hb c hc => mul_nonneg (by positivity) (hθ b hb c hc)) hgy hgx
    (fun x hx y hy hr => hfro (π x x) x hx y hy hr) hsens hinert
    (hend_row hD hε π Kal θ hπy hπx hherm hB hctx hrel)

end Row

end QUO2b
