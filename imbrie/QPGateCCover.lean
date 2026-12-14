import imbrie.QPGateCEv
import imbrie.QPRun
import imbrie.QPObs
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2RL
import imbrie.QPT2Cover
import imbrie.QPT2Code

/-! # QPGateCCover · route (C): the cover of `typeIIG` and its hypothesis structures

Round of 2026-12-08. Log: `QP_GATEC_log.md`. New file; no existing file edited.

* `CoverHypG` = `QPT2Cover.CoverHyp` with `cert : filtG` and ONE extra field `rl_gap` (the gap clause at
  `ext Q ω`); `typeIIG_cover` (same route as `QPT2Cover.typeII_cover`; `D_c^{gap}` from `rl_gate` + `rl_gap`).
* `RestHypG` = `QPT2Code.RestHyp` with `cert : filtG` and `rl_gap`; `toCoverHypG`.
* `restHypG`: `QPRLT2.restHyp` with the extra field supplied by `QPGateL.rl_gapOK` from exactly the
  hypotheses of `rl_gate` (`RLT2Hyp.tests_loc`, `PivOK`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical ENNReal Matrix.Norms.L2Operator
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPObs QPT2Cat QPT2RL QPT2Cover QPT2Code
open ImbrieModel.QPT2Moment (CertClass)

namespace QPGateC

variable {L : ℕ}

/-- **The cover hypotheses of route (C)**: `QPT2Cover.CoverHyp` with the Y filter on `D_c^{gap}` and the
gap clause of every record at `ext Q ω`. -/
structure CoverHypG (T : T2Par) (F : RuleFam) (γ : ℝ) where
  recs : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (_i : (St F γ ω L j).ord.idx)
    (_t : ShellIx (St F γ ω L j).aIdx), List (List Op × MSt)
  exec : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      execOps p.1 (init (CD.lo (key F γ ω L j i) + 1)) = some p.2
  short : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      (assemble p.1).length < budget T (grade F γ ω L j i)
  /-- the Y filter on `D_c^{gap}` -/
  cert : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      filtG T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2)
  mask_hard : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      ∀ x ∈ (toClass p.2).mask, x ∈ Qu (key F γ ω L j i) → (F.n γ).τ0 ≤ |transverse ω x|
  rl_gate : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      ∀ b ∈ (toClass p.2).piv,
        ((frun T F γ L (Qu (key F γ ω L j i)) (toClass p.2)
          (ext (QuC (key F γ ω L j i)) ω) (b.k + 1)).gt b.B).1 = 1
  /-- **THE ONE NEW FIELD**: the gap clause at `ext Q ω` (`QPGateL.rl_gapOK`) -/
  rl_gap : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      ext (QuC (key F γ ω L j i)) ω ∈ QPGateL.GapClause T F γ L (Qu (key F γ ω L j i)) (toClass p.2)
  rl_row : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs L ω j i t,
      ∀ r ∈ (toClass p.2).rows,
        rowVal T F γ L (Qu (key F γ ω L j i)) (toClass p.2) r (ext (QuC (key F γ ω L j i)) ω) =
          actRow F γ L ω r
  budget : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
        ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
            Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
          ((recs L ω j i t).map fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr
            max 0

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

theorem exists_rec_aboveG (H : CoverHypG T F γ) (hε : 0 < (F.P γ).ε) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) :
    ∃ p ∈ H.recs L ω j i t, CertClass.threshold (kOf T F γ) (F.P γ).ε (grade F γ ω L j i) <
      Zact T F γ L ω (grade F γ ω L j i) (toClass p.2) := by
  obtain ⟨hA, hMA⟩ := tM_lt_of_cap_lt_one hf.2.2.2.1 hf.2.2.2.2.2
  exact exists_mem_lt_of_lt_foldr_max (thr_lt_of_budget hε hA hMA (H.budget L ω j i t hf))

/-- **Membership in the class event on `D_c^{gap}`** at an actual capped shell. -/
theorem mem_classEvG_of_rec (H : CoverHypG T F γ) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx}
    (hf : CapFail F γ L ω j i t) {p : List Op × MSt} (hp : p ∈ H.recs L ω j i t)
    (hZ : CertClass.threshold (kOf T F γ) (F.P γ).ε (grade F γ ω L j i) <
      Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)) :
    ω ∈ classEvG T F γ L (QuC (key F γ ω L j i)) (Qu (key F γ ω L j i)) (toClass p.2)
      (grade F γ ω L j i) := by
  set Q := Qu (key F γ ω L j i)
  set S := QuC (key F γ ω L j i)
  have hQS : Q ⊆ S := Qu_subset_QuC _
  refine mem_classEvG_iff.mpr ⟨⟨⟨fun x hx => ?_, fun x hx hxQ => ?_, H.rl_gate L ω j i t hf p hp⟩,
    H.rl_gap L ω j i t hf p hp⟩, ?_⟩
  · have hu := hf.1
    obtain ⟨e1, e2, e3⟩ := blockEq_ext S ω x (hQS hx)
    exact ⟨e1 ▸ hu.2.1 x, e2 ▸ hu.1 x, e3 ▸ hu.2.2 x⟩
  · obtain ⟨-, e2, -⟩ := blockEq_ext S ω x (hQS hxQ)
    rw [← e2]
    exact H.mask_hard L ω j i t hf p hp x hx hxQ
  · refine lt_of_lt_of_eq hZ ?_
    unfold Zact
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [H.rl_row L ω j i t hf p hp _ (List.get_mem _ _)]

/-- **`typeII_cover` for `typeIIG`** (`QPT2Cover.typeII_cover`, same route). -/
theorem typeIIG_cover (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (H : CoverHypG T F γ) :
    ∀ L e, QPObs.capObs F γ L e ⊆ ⋃ n : ℕ, typeIIG T F γ L e (CD.scale e + n) := by
  intro L e ω hω
  obtain ⟨hu, hh, j, i, hi, hnc, ⟨t, ht, htt⟩, hk⟩ := hω
  have hacc := shell_accepted h hu i ht
  have hcap : Weak.cap (F.Pr γ ω) (St F γ ω L j) i t < 1 := htt.resolve_left (not_not.mpr hacc)
  have hf : CapFail F γ L ω j i t := ⟨hu, hh, hi, hnc, hacc, hcap⟩
  subst hk
  obtain ⟨p, hp, hZ⟩ := exists_rec_aboveG H h.valid.ε_pos hf
  have hmem := mem_typeIIG_of_prog (H.exec L ω j i t hf p hp) (H.short L ω j i t hf p hp)
    (H.cert L ω j i t hf p hp) (mem_classEvG_of_rec H hf hp hZ)
  refine Set.mem_iUnion.mpr ⟨grade F γ ω L j i - CD.scale (key F γ ω L j i), ?_⟩
  rw [Nat.add_sub_cancel' (scale_le_grade h hu hi)]
  exact hmem

/-! ## `RestHypG` and the cover from BX -/

/-- **`QPT2Code.RestHyp` of route (C)**: `cert : filtG` and the extra field `rl_gap`. -/
structure RestHypG (T : T2Par) (X : ActualBX F γ) : Prop where
  cert : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      filtG T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2)
  rl_gate : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      ∀ b ∈ (toClass p.2).piv,
        ((frun T F γ L (Qu (key F γ ω L j i)) (toClass p.2)
          (ext (QuC (key F γ ω L j i)) ω) (b.k + 1)).gt b.B).1 = 1
  rl_gap : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      ext (QuC (key F γ ω L j i)) ω ∈ QPGateL.GapClause T F γ L (Qu (key F γ ω L j i)) (toClass p.2)
  rl_row : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
      ∀ r ∈ (toClass p.2).rows,
        rowVal T F γ L (Qu (key F γ ω L j i)) (toClass p.2) r (ext (QuC (key F γ ω L j i)) ω) =
          QPT2RL.actRow F γ L ω r
  budget : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
        ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
            Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
          ((recs X L ω j i t).map fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr
            max 0

/-- **`CoverHypG` from BX** (`QPT2Code.toCoverHyp`, same fields). -/
def toCoverHypG (T : T2Par) (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (X : ActualBX F γ) {cQ hO hB cO cB cW : ℝ} (hC : CountHyp X cQ hO hB cO cB cW)
    (hE : (Kbits cQ hO hB cO cB cW + 1) * Real.log 2 ≤ Ecat T) (R : RestHypG T X) :
    CoverHypG T F γ where
  recs := recs X
  exec := exec X
  short := short T h X hC hE
  cert := R.cert
  mask_hard := mask_hard X
  rl_gate := R.rl_gate
  rl_gap := R.rl_gap
  rl_row := R.rl_row
  budget := R.budget

/-- **`RestHypG T X`**: `QPRLT2.restHyp` plus `rl_gap` from `QPGateL.rl_gapOK` (same hypotheses as
`rl_gate`: `RLT2Hyp.tests_loc` and `PivOK`). -/
theorem restHypG (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K)
    (hϑ : ∀ s, s ≤ 1 / 4 → T.ϑ s = 1) (hτ : 0 < F.bp.τ0) (X : ActualBX F γ) (R : QPRLT2.RLT2Hyp T F γ)
    (hR : QPRLT2.RowsOK X) (hP : QPRLT2.PivOK T X)
    (cert : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t,
        filtG T F γ L (key F γ ω L j i) (grade F γ ω L j i) (toClass p.2))
    (budget : ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
        ENNReal.ofReal ‖Weak.A (F.Pr γ ω) (St F γ ω L j) i t‖ ≤
          ENNReal.ofReal (Weak.tM (F.Pr γ ω) (St F γ ω L j) i t *
              Real.exp ((kOf T F γ).C * grade F γ ω L j i) * (F.P γ).ε ^ grade F γ ω L j i) *
            ((recs X L ω j i t).map fun p => Zact T F γ L ω (grade F γ ω L j i) (toClass p.2)).foldr
              max 0) :
    RestHypG T X :=
  ⟨cert, QPRLT2.rl_gate X hϑ R hP, QPGateL.rl_gapOK X R hP, QPRLT2.rl_row h hϑ hτ X R hR, budget⟩

end QPGateC
