import imbrie.QAEncoderProtectedPermutation

/-! # Initial permutation from the exterior correspondences -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open PX.PW

namespace QAProtected

namespace Reorder
variable {L : ℕ} {Z Y : GState L} {K V : Finset (Fin L)} {m : ℕ}

def applyLocal (A : I1RLDefs.LocIso K Y Y) (m : ℕ) (q : Y.st.pend.idx) :=
  if h : I1RLDefs.pSupp Y q ⊆ K ∧ (Y.ori q).I.Nonempty ∧ (Y.st.pend.entry q).grade < m then
    (A.ep ⟨q,h.1,h.2.1⟩).1
  else q

theorem applyLocal_inv (A : I1RLDefs.LocIso K Y Y) (m : ℕ) (q : Y.st.pend.idx) :
    applyLocal A.symm m (applyLocal A m q) = q := by
  by_cases h : I1RLDefs.pSupp Y q ⊆ K ∧ (Y.ori q).I.Nonempty ∧ (Y.st.pend.entry q).grade < m
  · let z : I1RLDefs.PSub K Y := ⟨q,h.1,h.2.1⟩
    have hs : I1RLDefs.pSupp Y (A.ep z).1 ⊆ K ∧ (Y.ori (A.ep z).1).I.Nonempty ∧
        (Y.st.pend.entry (A.ep z).1).grade < m :=
      ⟨(A.ep z).2.1,(A.ep z).2.2,(A.ep_grade z).trans_lt h.2.2⟩
    unfold applyLocal
    rw [dite_eq_left h,dite_eq_left hs]
    exact congrArg Subtype.val (A.ep.symm_apply_apply z)
  · unfold applyLocal
    rw [dite_eq_right h,dite_eq_right h]

private theorem perm_apply {α : Type*} (f g : α → α)
    (h1 : Function.LeftInverse g f) (h2 : Function.RightInverse g f) (x : α) :
    (⟨f, g, h1, h2⟩ : Equiv.Perm α) x = f x := rfl

private theorem applyLocal_grade (A : I1RLDefs.LocIso K Y Y) (m : ℕ) (q : Y.st.pend.idx) :
    (Y.st.pend.entry (applyLocal A m q)).grade = (Y.st.pend.entry q).grade := by
  unfold applyLocal
  split_ifs with h
  · exact A.ep_grade ⟨q,h.1,h.2.1⟩
  · rfl

private theorem applyLocal_live (A : I1RLDefs.LocIso K Y Y) (m : ℕ) (q : Y.st.pend.idx) :
    Y.geo.live (Y.orig (applyLocal A m q)) = Y.geo.live (Y.orig q) := by
  unfold applyLocal
  split_ifs with h
  · exact A.live_ep ⟨q,h.1,h.2.1⟩
  · rfl

private theorem applyLocal_origin (A : I1RLDefs.LocIso K Y Y) (m : ℕ) (q : Y.st.pend.idx) :
    (Y.ori (applyLocal A m q)).I = (Y.ori q).I := by
  unfold applyLocal
  split_ifs with h
  · exact A.ori_ep ⟨q,h.1,h.2.1⟩
  · rfl

def patch (A : I1RLDefs.LocIso K Y Y) (m : ℕ) : Reorder Y where
  perm := ⟨applyLocal A m,applyLocal A.symm m,applyLocal_inv A m,applyLocal_inv A.symm m⟩
  grade q :=
    (congrArg (fun z => (Y.st.pend.entry z).grade)
      (perm_apply (applyLocal A m) (applyLocal A.symm m) (applyLocal_inv A m) (applyLocal_inv A.symm m) q)).trans
      (applyLocal_grade A m q)
  live q :=
    (congrArg (fun z => Y.geo.live (Y.orig z))
      (perm_apply (applyLocal A m) (applyLocal A.symm m) (applyLocal_inv A m) (applyLocal_inv A.symm m) q)).trans
      (applyLocal_live A m q)
  origin q :=
    (congrArg (fun z => (Y.ori z).I)
      (perm_apply (applyLocal A m) (applyLocal A.symm m) (applyLocal_inv A m) (applyLocal_inv A.symm m) q)).trans
      (applyLocal_origin A m q)

private theorem patch_perm (A : I1RLDefs.LocIso K Y Y) (m : ℕ) (q : Y.st.pend.idx) :
    (patch A m).perm q = applyLocal A m q :=
  perm_apply (applyLocal A m) (applyLocal A.symm m) (applyLocal_inv A m) (applyLocal_inv A.symm m) q

theorem patch_out (A : I1RLDefs.LocIso K Y Y) {q : Y.st.pend.idx} (h : ¬ I1RLDefs.pSupp Y q ⊆ K) :
    (patch A m).perm q = q := by
  rw [patch_perm, applyLocal, dite_eq_right (fun hh => h hh.1)]

theorem patch_fixes (A : I1RLDefs.LocIso K Y Y) (m : ℕ) : (patch A m).Fixes m := by
  intro q hq
  rw [patch_perm, applyLocal, dite_eq_right (fun hh => Nat.not_lt_of_ge hq hh.2.2)]

theorem patch_support (A : I1RLDefs.LocIso K Y Y) (m : ℕ) (q : Y.st.pend.idx) :
    I1RLDefs.pSupp Y ((patch A m).perm q) = I1RLDefs.pSupp Y q := by
  rw [patch_perm, applyLocal]
  split_ifs with h
  · exact A.pSupp_ep ⟨q,h.1,h.2.1⟩
  · rfl

variable (E : I1RLDefs.LocIso (QUNear.UL L) Z Y)
  (hn : ∀ q, (Z.ori q).I.Nonempty) (hn' : ∀ q, (Y.ori q).I.Nonempty)

def adjust (E : I1RLDefs.LocIso (QUNear.UL L) Z Y) (A : I1RLDefs.LocIso K Z Y) (m : ℕ) : Reorder Y :=
  patch ((E.mono (Finset.subset_univ K)).symm.trans A) m

theorem adjust_in (A : I1RLDefs.LocIso K Z Y) (hA : I1RPVal.ValAgree A) (q : Z.st.pend.idx)
    (hq : I1RLDefs.pSupp Z q ⊆ K) (hl : (Z.st.pend.entry q).grade < m) :
    (Y.st.pend.entry ((adjust E A m).perm (QUNear.epU E hn hn' q))).op = (Z.st.pend.entry q).op := by
  let e := E.mono (Finset.subset_univ K)
  let v : I1RLDefs.PSub K Z := ⟨q,hq,hn q⟩
  have hh : I1RLDefs.pSupp Y (e.ep v).1 ⊆ K ∧ (Y.ori (e.ep v).1).I.Nonempty ∧
      (Y.st.pend.entry (e.ep v).1).grade < m :=
    ⟨(e.ep v).2.1,(e.ep v).2.2,(e.ep_grade v).trans_lt hl⟩
  have heq : QUNear.epU E hn hn' q = (e.ep v).1 := rfl
  rw [adjust, patch_perm, heq, applyLocal, dite_eq_left hh]
  change (Y.st.pend.entry (A.ep (e.ep.symm (e.ep v))).1).op = _
  rw [Equiv.symm_apply_apply]
  exact hA.pend v

end Reorder
end QAProtected
