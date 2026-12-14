import imbrie.QUPreLine
import imbrie.QPDRAeFin
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QUT1Ref
import imbrie.QUT1Zero

/-! # QUPreAe · upstream's a.e. row data `QPDRAe.FreeRowAe` at the first clock

Round QA (against upstream), goal 12 (`dr`), prefix `QUPre`. Log: `QU_PRE_log.md`. Target: the
field `dra : DRT1HypAe` of upstream's `QPDRAe.Remaining3Ae` (package DRAE, which replaced the
field `dr`), at the witnessed new rows of the first clock (`jOf F.par e = 0`).

At the first clock the row value on `Dr''` is `Fe = bareD + prefD` (`QUT1Ref.ext_clock0`,
`QUT1Zero.Fe_clock0`), and along the pivot line `u ↦ update z k₀ u` of a site `d` where the labels
differ, `Fe − a u = const + prefD` (`QUT1Zero.line_clock0`). So the fields of `FreeRowAe` are:
* `k₀, a, Ft, a_abs, ext`: `QUT1Zero` / `QUT1Ref` (proved there);
* **`lip`**: `lip_clock0`, **unconditional** (`QUPreLine.prefLine_lip`: the prefix part is `C¹`);
* **`der`**: `|∂_u prefD| ≤ 2/5` a.e. on the section (`PrefDer`, DR (8.3) at the first clock, prefix
  part). **Proved at a soft pivot** (`prefDer_soft`: `prefD` does not move); open at a hard pivot.

Headlines:
* `freeRowAe_clock0`: `FreeRowAe` at a first-clock witnessed row from `PrefDer` at one pivot;
* `freeRowAe_clock0_soft`: `FreeRowAe` at a first-clock witnessed row with a soft differing site,
  **no hypothesis**;
* `drT1HypAe_of_clock0`: `DRT1HypAe` from `PrefDer` at the rows of the first clock all of whose
  differing sites are hard (one pivot each) and the a.e. row data at the later clocks;
* `dr_F3_of_clock0`: the field `Remaining3.dr` at `F3 P q` from the same two inputs;
* `collar_not_conditions` (an obstruction to the obvious route for `PrefDer`): at the local mask the
  collar site `lo e` is hard while its `Γ` is only `|Γ| ≤ 1` on the product domain, so the
  hypothesis `Conditions` of upstream's prefix inventory `run_inventory` fails on part of it.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical NNReal
open MeasureTheory Set MBL ImbrieModel QPRun QPT1Def QPT1Price QPRLT1

namespace QUPreAe
open QUT1Ref QUT1Zero QUPreLine

/-- The pivot coefficient `a = spinSign(u_d) − spinSign(v_d)`. -/
abbrev aOf {L : ℕ} (r : RowKey) (d : Fin L) : ℝ :=
  spinSign ((labL r.2.2.1 : Config L) d) - spinSign ((labL r.2.2.2 : Config L) d)

/-- **DR (8.3) at the first clock, prefix part, a.e. form** (the open input of the field `der` of
`FreeRowAe`): along the pivot line through every point of the product domain, the prefix part of
the row value has derivative at most `2/5` at almost every point of the section. -/
def PrefDer (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) : Prop :=
  ∀ z ∈ QPDR.Prod (QPDRA.Ar (F.n γ).τ0 e r), ∀ᵐ s,
    s ∈ QPDRA.Ar (F.n γ).τ0 e r (kOf e d hd) →
      |deriv (fun u => prefD F γ L e r (Function.update z (kOf e d hd) u)) s| ≤ 2 / 5

/-- **`PrefDer` holds at a soft pivot** (`d ∈ Q` not in the row's hard set `μ_Q`). -/
theorem prefDer_soft (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (hdQ : ((d : ℕ) : ℤ) ∈ resBox e)
    (hsoft : ((d : ℕ) : ℤ) ∉ r.2.1) : PrefDer F γ L e r d hd := fun z _ =>
  Filter.Eventually.of_forall fun s _ => by
    rw [deriv_prefD_soft F γ L e r z d hd hdQ hsoft s, abs_zero]
    norm_num

section Rows
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
  {r : QPRLK.RowKey''}

/-- **A site where the labels of a witnessed new row differ lies in `Q`.** -/
theorem pivot_resBox (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty) {d : Fin L}
    (hdiff : (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d) : ((d : ℕ) : ℤ) ∈ resBox e := by
  obtain ⟨ω, -, H, μ, -, -, -, j, -, -, -, i, -, -, -, -, hB, u, v, -, hoff, -, hu1, hv1⟩ := hne
  by_contra hQ
  apply hdiff
  have h1 : ((d : ℕ) : ℤ) ∉ r.1.2.2.1 := fun hm => hQ (by
    rw [← hu1] at hm; exact (Finset.mem_filter.1 hm).1)
  have h2 : ((d : ℕ) : ℤ) ∉ r.1.2.2.2 := fun hm => hQ (by
    rw [← hv1] at hm; exact (Finset.mem_filter.1 hm).1)
  simp only [labL, h1, h2, ↓reduceIte]

/-- **The field `lip` at the first clock**, unconditional: the row's line function
`Fe − a u = const + prefD` is Lipschitz on every segment. -/
theorem lip_clock0 (h0 : jOf F.par e = 0) (z : coords e → ℝ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (s t : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun u => Fe F par' γ L e r.1 (Function.update z (kOf e d hd) u) - aOf r.1 d * u)
      (uIcc s t) := by
  obtain ⟨K, hK⟩ := prefLine_lip F γ L e r.1 z d hd s t
  refine ⟨K, ?_⟩
  rw [line_clock0 (F := F) (par' := par') (γ := γ) (r := r) h0 z d hd]
  intro x hx y hy
  simpa only [edist_add_left] using hK hx hy

/-- The derivative of the row's line function at the first clock is that of the prefix part. -/
theorem deriv_clock0 (h0 : jOf F.par e = 0) (z : coords e → ℝ) (d : Fin L)
    (hd : ((d : ℕ) : ℤ) ∈ CD.box e) (s : ℝ) :
    deriv (fun u => Fe F par' γ L e r.1 (Function.update z (kOf e d hd) u) - aOf r.1 d * u) s =
      deriv (fun u => prefD F γ L e r.1 (Function.update z (kOf e d hd) u)) s := by
  rw [line_clock0 (F := F) (par' := par') (γ := γ) (r := r) h0 z d hd, deriv_const_add]

/-- **`FreeRowAe` at a witnessed new row of the first clock**, from `PrefDer` at one pivot. -/
def freeRowAe_clock0 (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty)
    (h0 : jOf F.par e = 0) (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e)
    (hdiff : (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d)
    (hP : PrefDer F γ L e r.1 d hd) :
    QPDRAe.FreeRowAe F γ e r.1 (QPRLK.Dr'' F par' γ L e n r) (QPRLK.Fr'' F par' γ L e n r) where
  k₀ := kOf e d hd
  a := aOf r.1 d
  Ft := Fe F par' γ L e r.1
  a_abs := abs_spinSign_sub hdiff
  ext := ext_clock0 hne h0
  lip := fun z _ s t _ => lip_clock0 h0 z d hd s t
  der := fun z hz => by
    filter_upwards [hP z hz] with s hs hmem
    rw [deriv_clock0 h0 z d hd s]
    exact hs hmem

/-- **`FreeRowAe` at a witnessed new row of the first clock with a soft differing site**: no
hypothesis. -/
def freeRowAe_clock0_soft (hne : (QPRLK.rowBase'' F par' γ L e n r).Nonempty)
    (h0 : jOf F.par e = 0) (d : Fin L) (hdiff : (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d)
    (hsoft : ((d : ℕ) : ℤ) ∉ r.1.2.1) :
    QPDRAe.FreeRowAe F γ e r.1 (QPRLK.Dr'' F par' γ L e n r) (QPRLK.Fr'' F par' γ L e n r) :=
  freeRowAe_clock0 hne h0 d (resBox_subset_box e (pivot_resBox hne hdiff)) hdiff
    (prefDer_soft F γ L e r.1 d _ (pivot_resBox hne hdiff) hsoft)

end Rows

/-- **`DRT1HypAe` from the first clock and the later clocks**: at a witnessed new row of the first
clock all of whose differing sites are hard, `PrefDer` at one of them; at the later clocks, the a.e.
row data themselves (`hlate`, waiting for the gauge package). -/
theorem drT1HypAe_of_clock0 {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}
    (hpre : ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
      jOf F.par e = 0 →
      (∀ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d → ((d : ℕ) : ℤ) ∈ r.1.2.1) →
      ∃ (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e),
        (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d ∧ PrefDer F γ L e r.1 d hd)
    (hlate : ∀ L e n (r : QPRLK.RowKey''), (QPRLK.rowBase'' F par' γ L e n r).Nonempty →
      jOf F.par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe F γ e r.1 (QPRLK.Dr'' F par' γ L e n r)
          (QPRLK.Fr'' F par' γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe F γ e n r.1 (QPRLK.Dr'' F par' γ L e n r)
          (QPRLK.Fr'' F par' γ L e n r))) :
    QPDRAe.DRT1HypAe F par' γ := by
  refine ⟨fun L e n r hr => ?_⟩
  by_cases h0 : jOf F.par e = 0
  · left
    by_cases hs : ∃ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d ∧
        ((d : ℕ) : ℤ) ∉ r.1.2.1
    · obtain ⟨d, hdiff, hsoft⟩ := hs
      exact ⟨freeRowAe_clock0_soft hr h0 d hdiff hsoft⟩
    · have hall : ∀ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d →
          ((d : ℕ) : ℤ) ∈ r.1.2.1 := by
        intro d hdiff
        by_contra hh
        exact hs ⟨d, hdiff, hh⟩
      obtain ⟨d, hd, hdiff, hP⟩ := hpre L e n r hr h0 hall
      exact ⟨freeRowAe_clock0 hr h0 d hd hdiff hP⟩
  · exact hlate L e n r hr h0

/-- **The field `Remaining3.dr` at `F3 P q`** from the same two inputs (through upstream's
`QPDRAe.drT1Hyp''_F3_ofAe`). -/
theorem dr_F3_of_clock0 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ)
    (hpre : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e = 0 →
      (∀ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d → ((d : ℕ) : ℤ) ∈ r.1.2.1) →
      ∃ (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e),
        (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d ∧
          PrefDer (QXFinal3.F3 P q) γ L e r.1 d hd)
    (hlate : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3 P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3 P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3 P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3 P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3 P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3 P q) q.par1 γ L e n r))) :
    QPRLK.DRT1Hyp'' (QXFinal3.F3 P q) q.par1 γ QXFinal2.K1 :=
  QPDRAe.drT1Hyp''_F3_ofAe hγ (drT1HypAe_of_clock0 hpre hlate)

/-! ## The collar: the hardness clause of the prefix inventory fails on the product domain -/

/-- **The collar site `lo e` is hard for the local mask but not on the product domain.** At the
input with `Γ = 1` on the hard sites of `Q` and every other coordinate `0` (a point of
`Prod (Ar τ₀ e r)`), the clause `hard` of `Prefix.Inventory.Conditions` (`τ₀ ≤ |Γ_z|` at every
site the mask marks hard) fails at `lo e`. So the through-site inventory
`Prefix.Inventory.run_inventory` (the P2(M) bounds) does not apply on all of the product domain at
the local mask `maskL`: a uniform bound on the prefix part there (`PrefDer` at a hard pivot) needs
the anchor form `r_I ≥ |Γ_anchor|` of the window bound in place of `r_I ≥ τ₀`. -/
theorem collar_not_conditions (e : CD.Key) (hlh : CD.lo e ≤ CD.hi e) (r : RowKey)
    (χ : Birth.Stage.Cutoff) (nm : Birth.Stage.Numerics) (C : ℝ) (hτ : 0 < nm.τ0)
    (hτ1 : nm.τ0 ≤ 1) :
    ∃ x ∈ QPDR.Prod (QPDRA.Ar nm.τ0 e r),
      ¬ Prefix.Inventory.Conditions χ nm (maskL e r) (ofBox e x) C := by
  let x : coords e → ℝ := fun k => if k.1.2 = 1 ∧ k.1.1 ∈ r.2.1 ∧ k.1.1 ∈ resBox e then 1 else 0
  refine ⟨x, fun k => ?_, fun hC => ?_⟩
  · unfold QPDRA.Ar
    by_cases hc : k.1.2 = 1 ∧ k.1.1 ∈ resBox e
    · by_cases hr : k.1.1 ∈ r.2.1
      · have hx : x k = 1 := by simp [x, hc.1, hc.2, hr]
        simp only [hc, hr, and_self, ↓reduceIte, Set.mem_ofPred_eq, hx, abs_one]
        exact ⟨hτ1, le_rfl⟩
      · have hx : x k = 0 := by simp [x, hr]
        simp only [hc, hr, and_self, ↓reduceIte, Set.mem_ofPred_eq, hx, abs_zero]
        exact ⟨hτ, zero_le_one⟩
    · have hx : |x k| ≤ 1 := by
        simp only [x]
        split_ifs <;> norm_num
      simp only [hc, ↓reduceIte, Set.mem_ofPred_eq]
      exact hx
  · have hbox : CD.lo e ∈ CD.box e := by simp [CD.box, hlh]
    have hQ : CD.lo e ∉ resBox e := by simp [resBox]
    have hm : maskL e r (CD.lo e) = true := by simp [maskL, hQ]
    have h1 := hC.hard _ hm
    rw [transverse_ofBox_mem e x hbox] at h1
    have hx : x ⟨(CD.lo e, 1), Finset.mem_product.2 ⟨hbox, Finset.mem_univ _⟩⟩ = 0 := by
      simp [x, hQ]
    rw [hx, abs_zero] at h1
    linarith

end QUPreAe

/-! ## QRPC: generic versions at a constant record (`QR_PC_log.md`) -/

namespace QUPreAe
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

theorem dr_F3_of_clock0g {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3g Crec P q).InRange γ)
    (hpre : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3g Crec P q).par e = 0 →
      (∀ d : Fin L, (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d → ((d : ℕ) : ℤ) ∈ r.1.2.1) →
      ∃ (d : Fin L) (hd : ((d : ℕ) : ℤ) ∈ CD.box e),
        (labL r.1.2.2.1 : Config L) d ≠ labL r.1.2.2.2 d ∧
          PrefDer (QXFinal3.F3g Crec P q) γ L e r.1 d hd)
    (hlate : ∀ L e n (r : QPRLK.RowKey''),
      (QPRLK.rowBase'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r).Nonempty →
      jOf (QXFinal3.F3g Crec P q).par e ≠ 0 →
      Nonempty (QPDRAe.FreeRowAe (QXFinal3.F3g Crec P q) γ e r.1
          (QPRLK.Dr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r)) ∨
        Nonempty (QPDRAe.CoreRowAe (QXFinal3.F3g Crec P q) γ e n r.1
          (QPRLK.Dr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r)
          (QPRLK.Fr'' (QXFinal3.F3g Crec P q) q.par1 γ L e n r))) :
    QPRLK.DRT1Hyp'' (QXFinal3.F3g Crec P q) q.par1 γ QXFinal2.K1 :=
  QPDRAe.drT1Hyp''_F3_ofAeg hγ (drT1HypAe_of_clock0 hpre hlate)

end QUPreAe
