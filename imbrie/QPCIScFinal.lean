import imbrie.QPCIScRun
import imbrie.QPCIScTail
import imbrie.QPRaise

/-! # QPCIScFinal (package SCENE): the tail at the run, and `Scene` from the reduced hypotheses

Round QA (2026-12-07), package **SCENE**. Log: `QP_SCENE_log.md`.

`tail_run` proves the `tail` field of `SceneHyp` (CP2 (22)) from
* the ordinary floor (`ord_floor`: every ordinary record has grade `≥ b`),
* (J6) norms, the joint inventory `J10GI.ordw` (ordinary records and pending words together,
  `Σ w ≤ D^p` per anchor and grade, `D = Dprev (k+1)`), the origin floor (`pend_origin`:
  `n_o < b`, so every pending record of grade `≥ b` is a word),
* `iso` (CP2 §6.3 isolation, a field): an unassigned low pending record meeting `S_B ∩ Λ` is zero,
* `near` (a field): the anchors of grade-`p` records meeting `S_B ∩ Λ` lie in a set of at most
  `n (1 + κ p)` sites,
* constants: `D_* Γ ≤ Γ̄/4`, `Γ̄ ≤ 1`, `C_rem ≥ 4/3 + 4κ/9`.

`scene_final : LegalRunHyp → SceneHypR κ → Scene F γ c`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL
open scoped Matrix.Norms.L2Operator
open ImbrieModel PX PX.PW PX.RS PX.RP QPRaise

namespace QPCI.Sc

/-- The inventory of the test state (`J10GI` of the (ZN) pass). -/
theorem passZ_j10 {F : QPRun.RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) : J10GI (F.Pr γ ω) (passZ F γ ω L j) := by
  have hG := (QPFacts.run_inv h hω L j).1
  have hV : (F.Pr γ ω).Valid := PX.SH.withRq_valid F.bp h.valid
  exact (gpassZ_laws (L := L) (F.Pr γ ω) ω 0 θ0 K hV
    (PX.SJ.withRq_small F.bp (F.P γ) ω 0 h.small_θ)
    (PX.SJ.withRq_compat F.bp (F.P γ) ω 0 h.compat) hω).j10 _ hG

/-- **The reduced hypotheses of `Scene`** (`κ`: the anchor-count constant of `near`). -/
structure SceneHypR (F : QPRun.RuleFam) (γ : ℝ) (c : CIPar) (κ : ℝ) : Prop where
  /-- CP2 (24), S-frame form. -/
  ks_le : c.Ks ≤ F.bp.Kcmp
  /-- `S_B ∩ Λ` is a union of current cells. -/
  cells : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ c,
    ((passZ F γ ω L j).st.part.cell c ∩ NB F γ ω L j B).Nonempty →
      (passZ F γ ω L j).st.part.cell c ⊆ NB F γ ω L j B
  /-- CP2 §3: an assigned pending record lies inside `B`. -/
  pend_in : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ q,
    AsgPend (F.Pr γ ω) (passZ F γ ω L j) C q →
      (passZ F γ ω L j).st.part.phys ((passZ F γ ω L j).st.pend.entry q).base ⊆ clip L B
  /-- CP2 §3: an unassigned table acts trivially on `B ∩ Λ`. -/
  table_off : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ a K ρ,
    ((passZ F γ ω L j).st.atom a).kind = .table K ρ → ¬ (K ∩ clip L B).Nonempty →
      MFI.SupportedOn (clip L B)ᶜ ((passZ F γ ω L j).st.atom a).op
  /-- CP2 §6.3 (isolation, c1): a pending record of grade `< b` whose origin is not inside `C`
  and whose base meets `S_B ∩ Λ` is zero. -/
  iso : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ q,
    ((passZ F γ ω L j).st.pend.entry q).grade < (F.P γ).a (j + 2) →
    ¬ ((passZ F γ ω L j).ori q).I ⊆ clip L C → MeetsP (passZ F γ ω L j) (NB F γ ω L j B) q →
      ((passZ F γ ω L j).st.pend.entry q).op = 0
  /-- CP2 (18) + (21): anchors of grade-`p` records meeting `S_B ∩ Λ` lie in `≤ n(1 + κ p)` sites. -/
  near : ∀ L ω j C B R1, AtTest F γ ω L j C B R1 → ∀ n : ℕ,
    (n : ℤ) = (JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1 → ∀ p : ℕ,
    ∃ Y : Finset (Fin L), (Y.card : ℝ) ≤ n * (1 + κ * p) ∧
      (∀ i, MeetsO (passZ F γ ω L j) (NB F γ ω L j B) i →
        ((passZ F γ ω L j).st.ord.entry i).grade = p →
        ((passZ F γ ω L j).st.ord.entry i).anchor ∈ Y) ∧
      (∀ q, MeetsP (passZ F γ ω L j) (NB F γ ω L j B) q →
        ((passZ F γ ω L j).st.pend.entry q).grade = p →
        ((passZ F γ ω L j).st.pend.entry q).anchor ∈ Y)
  /-- constants: `κ ≥ 0`, `0 ≤ D_k`, `D_k Γ ≤ Γ̄/4` (CP2 `D_*/C_norm ≤ 1/4`), `Γ̄ ≤ 1`,
  `C_rem ≥ 4/3 + 4κ/9` (CP2 (21), honest value). -/
  κ_nonneg : 0 ≤ κ
  D_nonneg : ∀ k, 0 ≤ (F.P γ).Dprev k
  DΓ : ∀ k, (F.P γ).Dprev k * (F.P γ).Γ ≤ c.Gbar / 4
  Gbar_le : c.Gbar ≤ 1
  Crem_ge : 4 / 3 + 4 * κ / 9 ≤ c.Crem

/-- **CP2 (22) at the run**: the `tail` field of `SceneHyp`. -/
theorem tail_run {F : QPRun.RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts} {c : CIPar} {κ : ℝ}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) (hs : SceneHypR F γ c κ)
    {L : ℕ} {ω : Disorder} {j : ℕ} {C B : PP.Iv} {R1 : PP.Reg} (hat : AtTest F γ ω L j C B R1)
    (n : ℕ) (hnZ : (n : ℤ) = (JB F γ ω L j B).hi - (JB F γ ω L j B).lo + 1) :
    ‖tailOp (F.Pr γ ω) (passZ F γ ω L j) C (NB F γ ω L j B)‖ ≤
      c.Crem * n * c.Gbar ^ (F.P γ).a (j + 2) := by
  have hu := hat.1
  set Z := passZ F γ ω L j with hZ
  set P := F.Pr γ ω with hP
  set N := NB F γ ω L j B with hN
  set b := (F.P γ).a (j + 2) with hb
  have hI : InterWF P ω 0 Z.inter := passZ_interWF h hu L j
  have hJ := passZ_j10 h hu L j
  have hk : Z.st.k = j + 1 := passZ_k F γ ω L j
  have hPb : P.b Z.st.k = b := by rw [hk]; rfl
  set f : Z.st.ord.idx → Op L := fun i => if MeetsO Z N i then (Z.st.ord.entry i).op else 0
  set g : Z.st.pend.idx → Op L := fun q => if MeetsP Z N q then pendU P Z C q else 0
  have hsO : Summable fun i => ‖(Z.st.ord.entry i).op‖ := hI.j9.sum_ord
  have hsP : Summable fun q => ‖(Z.st.pend.entry q).op‖ := hI.j9.sum_pend
  have hf : Summable fun i => ‖f i‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hsO
    dsimp only [f]; split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hg : Summable fun q => ‖g q‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hsP
    dsimp only [g, pendU]; split_ifs
    · rw [norm_zero]; exact norm_nonneg _
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  have hT : tailOp P Z C N = (∑' i, f i) + ∑' q, g q := rfl
  rw [hT]
  refine (norm_add_le _ _).trans ?_
  have hYc := fun p => hs.near L ω j C B R1 hat n hnZ p
  choose Y hYcard hYo hYp using hYc
  have hDeq : ∀ k, P.Dprev k = (F.P γ).Dprev k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [Params.Dprev, ih]; rfl
  have hΓ : P.Γ = (F.P γ).Γ := rfl
  have hDk : (0 : ℝ) ≤ P.Dprev (Z.st.k + 1) := by rw [hDeq]; exact hs.D_nonneg (Z.st.k + 1)
  have hDΓ : P.Dprev (Z.st.k + 1) * P.Γ ≤ c.Gbar / 4 := by
    rw [hDeq, hΓ]; exact hs.DΓ (Z.st.k + 1)
  have hx : (0 : ℝ) ≤ P.Γ := by
    have := h.valid.ε_pos
    exact Real.rpow_nonneg this.le _
  have key := tail_tsum f g hf hg (fun i => (Z.st.ord.entry i).anchor)
    (fun i => (Z.st.ord.entry i).grade) (fun i => (Z.st.ord.entry i).weight)
    (fun q => (Z.st.pend.entry q).anchor) (fun q => (Z.st.pend.entry q).grade)
    (fun q => (Z.st.pend.entry q).weight) (b := b) (n := n) hx hDk hDΓ hs.Gbar_le
    hs.κ_nonneg Y ?_ ?_ ?_ hYcard
  · refine key.trans ?_
    have hGb0 : 0 ≤ c.Gbar := by
      have h1 := hs.DΓ 0
      have h2 : 0 ≤ (F.P γ).Dprev 0 * (F.P γ).Γ := mul_nonneg (hs.D_nonneg 0) hx
      linarith
    have hn0 : (0 : ℝ) ≤ n * c.Gbar ^ b := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hGb0 _)
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hs.Crem_ge hn0
  · intro i hi
    have hm : MeetsO Z N i := by
      by_contra hm; apply hi; simp only [f, hm, ↓reduceIte]
    have hfi : f i = (Z.st.ord.entry i).op := by simp only [f, hm, ↓reduceIte]
    refine ⟨ord_floor h hu L j i, ?_, hYo _ i hm rfl⟩
    rw [hfi]; exact hI.j6.ord i
  · intro q hq
    have hm : MeetsP Z N q := by
      by_contra hm; apply hq; simp only [g, hm, ↓reduceIte]
    have hna : ¬ AsgPend P Z C q := by
      intro ha; apply hq; simp only [g, pendU, hm, ha, ↓reduceIte]
    have hgq : g q = (Z.st.pend.entry q).op := by
      simp only [g, pendU, hm, hna, ↓reduceIte]
    have hge : b ≤ (Z.st.pend.entry q).grade := by
      by_contra hlt
      rw [not_le] at hlt
      apply hq
      rw [hgq]
      refine hs.iso L ω j C B R1 hat q hlt ?_ hm
      intro hsub
      exact hna ⟨by rw [hPb]; exact hlt, (pend_origin h hu L j q).1, hsub⟩
    refine ⟨hge, ?_, hYp _ q hm rfl⟩
    rw [hgq]; exact hI.j6.pend q
  · intro yy pp s t hs' ht'
    have := hJ.ordw yy pp s t (fun i hi => ⟨(hs' i hi).2.1, (hs' i hi).2.2⟩) (fun q hq => by
      refine ⟨(ht' q hq).2.1, (ht' q hq).2.2, ?_⟩
      have hm : MeetsP Z N q := by
        by_contra hm; apply (ht' q hq).1; simp only [g, hm, ↓reduceIte]
      have hna : ¬ AsgPend P Z C q := by
        intro ha; apply (ht' q hq).1; simp only [g, pendU, hm, ha, ↓reduceIte]
      have hlt := (pend_origin h hu L j q).2.2.2.1
      have hge : b ≤ (Z.st.pend.entry q).grade := by
        by_contra hlt'
        rw [not_le] at hlt'
        apply (ht' q hq).1
        simp only [g, pendU, hm, hna, ↓reduceIte]
        refine hs.iso L ω j C B R1 hat q hlt' ?_ hm
        intro hsub
        exact hna ⟨by rw [hPb]; exact hlt', (pend_origin h hu L j q).1, hsub⟩
      rw [← (ht' q hq).2.2]; omega)
    exact this

/-- **`QPCI.Scene` for the actual run** from `LegalRunHyp` and the reduced hypotheses. -/
theorem scene_final {F : QPRun.RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts} {c : CIPar} {κ : ℝ}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K) (hs : SceneHypR F γ c κ) :
    Scene F γ c :=
  scene_run h ⟨hs.ks_le, hs.cells, hs.pend_in, hs.table_off,
    fun _ _ _ _ _ _ hat n hnZ => tail_run h hs hat n hnZ⟩

end QPCI.Sc
