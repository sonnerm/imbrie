import imbrie.FCRun
import imbrie.I1OpStep
import imbrie.I1WRun

/-! # QCInv · the grade floor of what a birth's rotation carries (task QCInv)

A strong step carries by its rotation `Tall` (`PX.Record.carry`: `T g T*`) exactly two classes of records
(`QCRem.out_ord_idx`, `out_pend_idx`): EVERY ordinary record of the state after the completed pass, and the
pending records that are neither assigned nor released. Claim (α): what the rotation of a birth of tag
`m_b = a_K` (`K` the PX clock of the post-pass state) carries has grade `≥ m_b + 1`.

**Ordinary records: TRUE, with the next tag as floor, for every completed run** (any history, any rule,
primitives and refusal), by induction on the definitions:
* `ordGe_cpassC`: after the completed pass `FC.cpassC`, every ordinary record has grade `≥ b_K = a_{K+1}`
  (unselected records: not in the window `[a_K, b_K)` and `≥ a_K`; words: seed plus at least one accepted
  shell, `a_K + a′_K ≥ a_{K+1}` by (Sch), `PX.Params.Valid.a_step`). Hypotheses: `P.Valid`, the floor `a_K`
  before the pass, and finiteness of the selection window `Weak.selSet` (for an infinite window the rule
  selects nothing, `Weak.sel = ∅`, and the floor fails: this is the only exception on this side).
* `ordGe_opStep`: the step keeps the grades of the carried records, and a released pending record has grade
  `≥ b_K` by the release rule (`I1OpStep.stepData.rel`).
* `ordGe_wRunC`, `ordGe_post_wRunC`: at every clock of `FC.wRunC`, before the pass `≥ a_K`, after the pass
  `≥ a_{K+1}`; `ord_floor_birth`: hence `≥ a_K + 1` at the birth (`a` strictly increasing).

**Pending records: NOT a consequence of the definitions.**
* `Covered`: the origin of the pending record is live and its interval lies in the core `C_τ` of some birth of
  the step. `stays_iff`: **a pending record stays pending (and is carried by `Tall`) iff it is not covered**,
  whatever its grade: a covered record is assigned when its grade is `< b_K` (`RS.AsgPend`) and released when
  it is `≥ b_K`.
* So the pending records below the floor that the rotation carries are exactly the UNCOVERED ones of grade
  `< b_K` (`LowStay`, `lowStay_iff`): dead origin, or origin interval inside no core of the clock. Nothing in
  the step bounds their grade from below, and nothing keeps them off the new cells.
* `PendIso`: the isolation statement that (α) needs for the pending ledger: `Tall` fixes every `LowStay`
  record. `pend_floor_of_iso`: under it, a staying pending record that `Tall` moves has grade `≥ b_K`.
  For the canonical run of an actual sample this is CP2's isolation (the content of `QPCI.Reg.IsoHyp`); for
  the completed run along a formal history the paper notes (`CP2_TypeII_Structure.md` §3, last paragraph) say
  it can fail. No witness is built here.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL ImbrieModel PX PX.PW PX.RS PX.RP

namespace QCInv

open I1OpStep I1WRun PX.FC

variable {L : ℕ}

/-! ## 1. Ordinary records -/

/-- Every ordinary record of the state has grade at least `m`. -/
def OrdGe (X : State L) (m : ℕ) : Prop := ∀ i, m ≤ (X.ord.entry i).grade

/-- The principal of an accepted shell of the completed pass is a selected record. -/
theorem acc_sel (P : Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)
    (x : FC.AccIx P X π lng) : x.1.1 ∈ Weak.sel P X := by
  have h := x.2
  unfold FC.accSet at h
  obtain ⟨i, hi, h⟩ := Finset.mem_biUnion.1 h
  obtain ⟨t, _, h⟩ := Finset.mem_image.1 h
  have e : x.1.1 = i := by rw [← h]
  rw [e]
  exact (Finset.mem_filter.1 hi).1

/-- **After the completed pass every ordinary record has grade `≥ b_K`** (`K` the PX clock), for every
primitive and refusal: from the floor `a_K` before the pass, (Sch), and a finite selection window. -/
theorem ordGe_cpassC (P : Params) (hP : P.Valid) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) (h : OrdGe Y.st (P.a Y.st.k))
    (hfin : (Weak.selSet P Y.st).Finite) : OrdGe (FC.cpassC P Y π lng).st (P.b Y.st.k) := by
  have hmem : ∀ i, i ∈ Weak.sel P Y.st ↔ i ∈ Weak.selSet P Y.st := by
    intro i
    unfold Weak.sel
    simp only [hfin, dite_true]
    exact hfin.mem_toFinset
  have hfl : ∀ i : Y.st.ord.idx, i ∉ Weak.sel P Y.st → P.b Y.st.k ≤ (Y.st.ord.entry i).grade := by
    intro i hi
    rw [hmem] at hi
    have h1 := h i
    unfold Weak.selSet at hi
    simp only [Set.mem_ofPred_eq, not_and, not_lt] at hi
    exact hi h1
  have hsel : ∀ i, i ∈ Weak.sel P Y.st → P.a Y.st.k ≤ (Y.st.ord.entry i).grade :=
    fun i hi => ((hmem i).1 hi).1
  rintro (⟨i, hi⟩ | ⟨⟨m, ⟨⟨s, f⟩, hm, hret⟩⟩, -⟩)
  · exact hfl i hi
  · show P.b Y.st.k ≤ (Y.st.ord.entry s.1.1).grade +
      ∑ i, Weak.tGrade P Y.st (f i).1.1 (f i).1.2
    by_cases hs : s.1.1 ∈ Weak.sel P Y.st
    · have h1 := hsel _ hs
      have h2 : Weak.tGrade P Y.st (f ⟨0, hm⟩).1.1 (f ⟨0, hm⟩).1.2 ≤
          ∑ i, Weak.tGrade P Y.st (f i).1.1 (f i).1.2 :=
        Finset.single_le_sum (f := fun i => Weak.tGrade P Y.st (f i).1.1 (f i).1.2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have h3 : P.ashell Y.st.k ≤ Weak.tGrade P Y.st (f ⟨0, hm⟩).1.1 (f ⟨0, hm⟩).1.2 :=
        (Weak.ashell_le_reset' P Y.st hP (hsel _ (acc_sel P Y.st π lng _))).trans
          (Weak.reset_le_tGrade P Y.st _ _)
      have h4 := hP.a_step Y.st.k
      unfold Params.b
      omega
    · have := hfl _ hs
      omega

/-- **After the strong step every ordinary record still has grade `≥ m`**, when those of the post-pass state
have and `m ≤ b_K`: a carried record keeps its grade, a released pending record has grade `≥ b_K`. -/
theorem ordGe_opStep (P : Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) {m : ℕ} (h : OrdGe Z.st m) (hb : m ≤ P.b Z.st.k) :
    OrdGe (opStep P D c Z F bs).1.st m := by
  rintro (i | q)
  · exact h i
  · have hq : (decide (P.b Z.st.k ≤ (Z.st.pend.entry q.1).grade) &&
        sRet Z bs (Z.orig q.1)) = true := q.2.2
    rw [Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hb.trans hq.1

section Run
variable (par : I1FRun.Params) (W : WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (F0 : PP.Reg) (H : I1Hist.Hist)

/-- **The floor of the ordinary ledger at every clock of a completed run**: `≥ a_K` before the pass, from the
same at the start, (Sch), and finite selection windows along the run. -/
theorem ordGe_wRunC (hP : W.P.Valid)
    (h0 : OrdGe (wRunC par W D ω o Y0 F0 H 0).Y.st (W.P.a (wRunC par W D ω o Y0 F0 H 0).Y.st.k))
    (hfin : ∀ j, (Weak.selSet W.P (wRunC par W D ω o Y0 F0 H j).Y.st).Finite) (j : ℕ) :
    OrdGe (wRunC par W D ω o Y0 F0 H j).Y.st (W.P.a (wRunC par W D ω o Y0 F0 H j).Y.st.k) := by
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hpass : OrdGe (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st
        (W.P.b (wRunC par W D ω o Y0 F0 H j).Y.st.k) :=
      ordGe_cpassC W.P hP (wRunC par W D ω o Y0 F0 H j).Y _ _ ih (hfin j)
    exact ordGe_opStep W.P D _ (wPassC par W (wRunC par W D ω o Y0 F0 H j)) _ _ hpass le_rfl

/-- **After the completed pass of every clock: grade `≥ b_K = a_{K+1}`.** This is the state on which the
births of the clock act. -/
theorem ordGe_post_wRunC (hP : W.P.Valid)
    (h0 : OrdGe (wRunC par W D ω o Y0 F0 H 0).Y.st (W.P.a (wRunC par W D ω o Y0 F0 H 0).Y.st.k))
    (hfin : ∀ j, (Weak.selSet W.P (wRunC par W D ω o Y0 F0 H j).Y.st).Finite) (j : ℕ) :
    OrdGe (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st
      (W.P.b (wRunC par W D ω o Y0 F0 H j).Y.st.k) :=
  ordGe_cpassC W.P hP _ _ _ (ordGe_wRunC par W D ω o Y0 F0 H hP h0 hfin j) (hfin j)

/-- **(α) for the ordinary ledger**: every ordinary record that the births of a clock carry has grade at
least `a_K + 1`, `a_K` the tag of those births (`K` the PX clock of the post-pass state). -/
theorem ord_floor_birth (hP : W.P.Valid)
    (h0 : OrdGe (wRunC par W D ω o Y0 F0 H 0).Y.st (W.P.a (wRunC par W D ω o Y0 F0 H 0).Y.st.k))
    (hfin : ∀ j, (Weak.selSet W.P (wRunC par W D ω o Y0 F0 H j).Y.st).Finite) (j : ℕ)
    (i : (wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.ord.idx) :
    W.P.a (wRunC par W D ω o Y0 F0 H j).Y.st.k + 1 ≤
      ((wPassC par W (wRunC par W D ω o Y0 F0 H j)).st.ord.entry i).grade := by
  have h := ordGe_post_wRunC par W D ω o Y0 F0 H hP h0 hfin j i
  have hlt : W.P.a (wRunC par W D ω o Y0 F0 H j).Y.st.k <
      W.P.a ((wRunC par W D ω o Y0 F0 H j).Y.st.k + 1) := hP.a_mono (Nat.lt_succ_self _)
  unfold Params.b at h
  omega

end Run

/-! ## 2. Pending records -/

section Pend
variable (P : Params) (D : Diag L) (Z : GState L) (R' : PP.Reg)
  (bs : List (PP.Iv × PP.Iv × PP.Iv))

/-- **A covered pending record**: live origin whose interval lies in the core `C_τ` of a birth of the
step. -/
def Covered (q : Z.st.pend.idx) : Prop :=
  Z.geo.live (Z.orig q) = true ∧ ∃ τ : TIx L bs, (Z.ori q).I ⊆ clip L (tC τ)

/-- A pending record is unassigned iff it is not (below the floor and covered). -/
theorem asgQ_none_iff (q : Z.st.pend.idx) :
    (stepData P D Z R' bs).asgQ q = none ↔
      ¬ ((Z.st.pend.entry q).grade < P.b Z.st.k ∧ Covered Z bs q) := by
  show (if h : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q then some (Classical.choose h) else none) =
    none ↔ _
  constructor
  · rintro h ⟨hg, hl, τ, hτ⟩
    have hex : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q := ⟨τ, hg, hl, hτ⟩
    simp only [hex, ↓reduceDIte] at h
    exact absurd h (Option.some_ne_none _)
  · intro h
    have hex : ¬ ∃ τ : TIx L bs, AsgPend P Z (tC τ) q := by
      rintro ⟨τ, hg, hl, hτ⟩
      exact h ⟨hg, hl, τ, hτ⟩
    simp only [hex, ↓reduceDIte]

/-- A pending record is released iff its grade is `≥ b_K` and it is covered. -/
theorem rel_iff (q : Z.st.pend.idx) :
    (stepData P D Z R' bs).rel q = true ↔
      (P.b Z.st.k ≤ (Z.st.pend.entry q).grade ∧ Covered Z bs q) := by
  show (decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q)) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_eq]
  unfold sRet Covered
  rw [decide_eq_true_eq]
  rfl

/-- **A pending record stays pending, and is carried by `Tall`, iff it is not covered**, whatever its
grade. -/
theorem stays_iff (q : Z.st.pend.idx) :
    ((stepData P D Z R' bs).asgQ q = none ∧ (stepData P D Z R' bs).rel q = false) ↔
      ¬ Covered Z bs q := by
  rw [asgQ_none_iff, ← Bool.not_eq_true, rel_iff]
  constructor
  · rintro ⟨h1, h2⟩ hc
    by_cases hg : (Z.st.pend.entry q).grade < P.b Z.st.k
    · exact h1 ⟨hg, hc⟩
    · exact h2 ⟨not_lt.1 hg, hc⟩
  · intro h
    exact ⟨fun hh => h hh.2, fun hh => h hh.2⟩

/-- **The pending records below the next floor that the step carries**: grade `< b_K`, not covered. -/
def LowStay (q : Z.st.pend.idx) : Prop :=
  (Z.st.pend.entry q).grade < P.b Z.st.k ∧ ¬ Covered Z bs q

theorem lowStay_iff (q : Z.st.pend.idx) :
    LowStay P Z bs q ↔ ((Z.st.pend.entry q).grade < P.b Z.st.k ∧
      (stepData P D Z R' bs).asgQ q = none ∧ (stepData P D Z R' bs).rel q = false) := by
  unfold LowStay
  rw [stays_iff]

/-- **The isolation statement (α) needs for the pending ledger**: the rotation of the step fixes every
pending record below the floor that stays. Not a consequence of the definitions of the step. -/
def PendIso : Prop :=
  ∀ q, LowStay P Z bs q →
    ((stepData P D Z R' bs).Tall : Op L) * (Z.st.pend.entry q).op *
        star ((stepData P D Z R' bs).Tall : Op L) = (Z.st.pend.entry q).op

/-- Under `PendIso`, a staying pending record that the rotation moves has grade `≥ b_K`. -/
theorem pend_floor_of_iso (h : PendIso P D Z R' bs) (q : Z.st.pend.idx)
    (hs : (stepData P D Z R' bs).asgQ q = none ∧ (stepData P D Z R' bs).rel q = false)
    (hmv : ((stepData P D Z R' bs).Tall : Op L) * (Z.st.pend.entry q).op *
        star ((stepData P D Z R' bs).Tall : Op L) ≠ (Z.st.pend.entry q).op) :
    P.b Z.st.k ≤ (Z.st.pend.entry q).grade := by
  by_contra hg
  exact hmv (h q ⟨not_le.1 hg, (stays_iff P D Z R' bs q).1 hs⟩)

end Pend

end QCInv
