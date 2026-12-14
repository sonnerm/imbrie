import imbrie.DTList
import imbrie.I1H5Frame
import imbrie.I1H5Core
import imbrie.I1TCover
import imbrie.I1FEmb
import imbrie.I1FEmbZ
import imbrie.I1FTens
import imbrie.I1UGate

/-!
# DTF1 · item F1 of the DT round: DT1 at a state (`frameRes_of`)

Work order `DT_workorder.md` item F1; design `DT_design.md` §1, §1.1. Log: `DT_F1_log.md`.

* `atomic_of_factors` (the prefix atomicity, abstract): an ordered product of factors (`FacOK`,
  `Ordered`) in which every factor either has its guard inside `A` or commutes with every `Z_i`,
  `i ∈ A`, conjugates every `Z`-projector of `A` into a rank-one projector on `A`. The factors with guard
  outside `A` move to the left (`prod_map_filter`): an inner factor left of an outer one with meeting
  guards would contain the outer guard (nesting), hence put it inside `A`.
* `mem_pre`, `pre_mono`, `mem_pre_iff_of_mem_B`: the prefix sets of a list of cores.
* `guard_sub_pre` (`RegOrd`): the guard of the `j`-th core of `regIn F` lies in `A_{j+1}`.
* `facClass` (`Placed`, `RegOrd`, `RegDisj`): every factor of the frame is inner or outer for `A_k`.
* `frameRes_of'`: the statement of `DTDefs.frameRes_of`.

Import: `DTDefs` imports this file (one-line proof of `frameRes_of`), so this file imports only the
prerequisites of `DTDefs` and carries verbatim copies of `RegOrd`, `wtab`, `eT`, `TabLoc`, `GapInv`
(namespace `PX.DT.F1`); they are definitionally the root's, and `frameRes_of` closes by `exact`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace PX.DT.F1

open MBL Matrix PX PX.RS I1TCover I1H5Frame I1H5Core I1FEmb I1FEmbZ I1FTens I1UGate

variable {L : ℕ}

/-! ## Copies of the root definitions (`DTDefs`, verbatim) -/

/-- Copy of `DTDefs.RegOrd`. -/
def RegOrd (F : PP.Reg) : Prop := F.cores.Pairwise fun P Q => ¬ P.guard.Meets Q.iv

/-- Copy of `DTDefs.wtab`. -/
def wtab (X : State L) (K : Finset (Fin L)) : Op L :=
  ∑ j ∈ univ.filter (fun j => IsTabOf X j K), (X.atom j).op

/-- Copy of `DTDefs.eT`. -/
def eT (X : State L) (F : PP.Reg) (k : ℕ) (z : Config L) : ℝ :=
  match (regIn (L := L) F)[k]? with
  | some Pc => (wtab X (clip L Pc.iv) z z).re
  | none => 0

/-- Copy of `DTDefs.TabLoc`. -/
def TabLoc (X : State L) (F : PP.Reg) : Prop :=
  ∀ Pc ∈ regIn (L := L) F, I1FTens.Loc (clip L Pc.guard) (wtab X (clip L Pc.iv))

/-- Copy of `DTDefs.GapInv`. -/
def GapInv (X : State L) (F : PP.Reg) (gt : PP.Iv → ℝ × ℝ) : Prop :=
  ∀ Pc ∈ regIn (L := L) F, (gt Pc.iv).1 ≠ 0 → (gt Pc.iv).2 ≠ 0 ∧
    ∀ z z' : Config L, (∀ i, i ∉ clip L Pc.iv → z i = z' i) → z ≠ z' →
      |(gt Pc.iv).2| < |(wtab X (clip L Pc.iv) z z).re - (wtab X (clip L Pc.iv) z' z').re|

/-- Copy of `DTDefs.tabSum_eq_phys_wtab`. -/
theorem tabSum_eq_phys_wtab (X : State L) (K : Finset (Fin L)) :
    tabSum X K = I1OpPhys.phys X (wtab X K) := by
  unfold tabSum wtab
  exact (I1VFrame.phys_sum _ X _).symm

/-! ## The prefix atomicity, abstract -/

/-- **Prefix atomicity of an ordered product of factors.** -/
theorem atomic_of_factors (l : List (Fac L)) (hok : ∀ f ∈ l, FacOK f) (hord : Ordered l)
    (A : Finset (Fin L))
    (hcl : ∀ f ∈ l, clip L f.S ⊆ A ∨ ∀ i ∈ A, Commute f.U (Zs i)) (s : Cfg A) :
    Atomic A (star (l.map Fac.U).prod * zproj A s * (l.map Fac.U).prod) := by
  let p : Fac L → Bool := fun f => !decide (clip L f.S ⊆ A)
  have hp : ∀ f, p f = true ↔ ¬ clip L f.S ⊆ A := fun f => by simp [p]
  have hp' : ∀ f, p f = false ↔ clip L f.S ⊆ A := fun f => by simp [p]
  have hord' : l.Pairwise
      (fun f g => ¬ Disjoint (clip L f.S) (clip L g.S) → clip L g.S ⊆ clip L f.S) := hord
  have e := prod_map_filter Fac.U p l (hord'.imp_of_mem fun {a b} ha hb hab hpa hpb => by
    have ha' : clip L a.S ⊆ A := (hp' a).1 hpa
    have hb' : ¬ clip L b.S ⊆ A := (hp b).1 hpb
    by_cases hd : Disjoint (clip L a.S) (clip L b.S)
    · exact (hok a ha).loc.commute (hok b hb).loc hd
    · exact absurd ((hab hd).trans ha') hb')
  have hC : IsU ((l.filter p).map Fac.U).prod := isU_list_prod _ fun x hx => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    exact (hok f (List.mem_filter.1 hf).1).U
  have hW : IsU ((l.filter (fun a => !p a)).map Fac.U).prod := isU_list_prod _ fun x hx => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    exact (hok f (List.mem_filter.1 hf).1).U
  have hWl : Loc A ((l.filter (fun a => !p a)).map Fac.U).prod := loc_list_prod _ fun x hx => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
    exact (hok f h1).loc.mono ((hp' f).1 (by simpa using h2))
  have hCz : Commute ((l.filter p).map Fac.U).prod (zproj A s) := by
    refine Commute.list_prod_left _ _ fun x hx => ?_
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
    rcases hcl f h1 with h | h
    · exact absurd h ((hp f).1 h2)
    · exact commute_zproj h s
  rw [e]
  generalize ((l.filter p).map Fac.U).prod = C at hC hCz
  generalize ((l.filter (fun a => !p a)).map Fac.U).prod = W at hW hWl
  have e2 : star (C * W) * zproj A s * (C * W) = star W * zproj A s * W := by
    rw [star_mul]
    calc star W * star C * zproj A s * (C * W) = star W * (star C * (zproj A s * C)) * W := by
          simp only [mul_assoc]
      _ = star W * zproj A s * W := by
          rw [← hCz.eq, ← mul_assoc (star C), hC.1, one_mul]
  rw [e2]
  exact atomic_conj (atomic_zproj A s) hWl hW

/-! ## The prefix sets -/

theorem mem_pre {cl : List (I1FRun.Core L)} {i : Fin L} : ∀ k,
    i ∈ pre cl k ↔ i ∈ freeL cl ∨ ∃ j, ∃ h : j < cl.length, j < k ∧ i ∈ (cl[j]'h).B
  | 0 => by simp [pre]
  | k + 1 => by
    rw [pre, Finset.mem_union, mem_pre k]
    constructor
    · rintro ((h | ⟨j, hj, hjk, hi⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨j, hj, by omega, hi⟩
      · cases hk : cl[k]? with
        | none => simp [hk] at h
        | some P =>
          rw [hk] at h
          simp only [Option.map_some, Option.getD_some] at h
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hk
          exact Or.inr ⟨k, hlt, by omega, h⟩
    · rintro (h | ⟨j, hj, hjk, hi⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hjk with h | rfl
        · exact Or.inl (Or.inr ⟨j, hj, h, hi⟩)
        · right
          rw [List.getElem?_eq_getElem hj]
          simpa using hi

theorem pre_mono {cl : List (I1FRun.Core L)} {k k' : ℕ} (h : k ≤ k') : pre cl k ⊆ pre cl k' := by
  intro i hi
  rw [mem_pre] at hi ⊢
  rcases hi with hi | ⟨j, hj, hjk, hi⟩
  · exact Or.inl hi
  · exact Or.inr ⟨j, hj, by omega, hi⟩

theorem exists_B_of_not_free {cl : List (I1FRun.Core L)} {i : Fin L} (h : i ∉ freeL cl) :
    ∃ j, ∃ hj : j < cl.length, i ∈ (cl[j]'hj).B := by
  simp only [freeL, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at h
  obtain ⟨P, hP, hi⟩ := h
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hP
  exact ⟨j, hj, hi⟩

/-- A site of the `j`-th core is processed before the `k`-th core iff `j < k` (disjoint cores). -/
theorem mem_pre_iff_of_mem_B {cl : List (I1FRun.Core L)}
    (hd : cl.Pairwise fun P Q => Disjoint P.B Q.B) {j : ℕ} (hj : j < cl.length) {i : Fin L}
    (hi : i ∈ (cl[j]'hj).B) (k : ℕ) : i ∈ pre cl k ↔ j < k := by
  rw [mem_pre]
  constructor
  · rintro (h | ⟨j', hj', hjk, hi'⟩)
    · simp only [freeL, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact absurd hi (h _ (List.getElem_mem hj))
    · by_contra hn
      have hne : j' ≠ j := fun e => hn (e ▸ hjk)
      have hpw := List.pairwise_iff_getElem.1 hd
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact Finset.disjoint_left.1 (hpw j' j hj' hj h) hi' hi
      · exact Finset.disjoint_left.1 (hpw j j' hj hj' h) hi hi'
  · intro h
    exact Or.inr ⟨j, hj, h, hi⟩

/-! ## The register -/

section Reg

variable {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ}

theorem coreList_getElem (j : ℕ) (hj : j < (coreList X F gt).length) :
    (coreList X F gt)[j]'hj =
      coreOfReg X gt ((regIn (L := L) F)[j]'(by simpa [coreList] using hj)) := by
  simp [coreList]

theorem coreList_B (j : ℕ) (hj : j < (coreList X F gt).length) :
    ((coreList X F gt)[j]'hj).B = clip L ((regIn (L := L) F)[j]'(by simpa [coreList] using hj)).iv := by
  rw [coreList_getElem]
  rfl

theorem coreList_disj (hR : RegDisj F) :
    (coreList X F gt).Pairwise fun P Q => Disjoint P.B Q.B := by
  unfold coreList
  rw [List.pairwise_map]
  exact ((show F.cores.Pairwise _ from hR).sublist List.filter_sublist).imp fun h =>
    I1UBirth.disjoint_clip h

theorem mem_regIn {P : PP.Core} (hP : P ∈ F.cores) (hne : (clip L P.iv).Nonempty) :
    P ∈ regIn (L := L) F :=
  List.mem_filter.2 ⟨hP, decide_eq_true hne⟩

/-- **The guard of the `j`-th core is processed with it** (`RegOrd`). -/
theorem guard_sub_pre (hR : RegDisj F) (hO : RegOrd F) (j : ℕ)
    (hj : j < (regIn (L := L) F).length) :
    clip L ((regIn (L := L) F)[j]'hj).guard ⊆ pre (coreList X F gt) (j + 1) := by
  intro i hi
  by_cases hf : i ∈ freeL (coreList X F gt)
  · exact pre_mono (Nat.zero_le _) (by rw [mem_pre]; exact Or.inl hf)
  obtain ⟨j', hj', hi'⟩ := exists_B_of_not_free hf
  rw [mem_pre_iff_of_mem_B (coreList_disj hR) hj' hi']
  by_contra hn
  have hlt : j < j' := by omega
  rw [coreList_B] at hi'
  have hO' : (regIn (L := L) F).Pairwise fun P Q => ¬ P.guard.Meets Q.iv :=
    (show F.cores.Pairwise _ from hO).sublist List.filter_sublist
  have := List.pairwise_iff_getElem.1 hO' j j' hj (by simpa [coreList] using hj') hlt
  exact Finset.disjoint_left.1 (I1UBirth.disjoint_clip this) hi hi'

/-- **Every factor of the frame is inner or outer for the prefix `A_k`.** -/
theorem facClass (hR : RegDisj F) (hO : RegOrd F) {f : Fac L} (hf : FacOK f) (hp : Placed F f)
    (k : ℕ) :
    clip L f.S ⊆ pre (coreList X F gt) k ∨
      ∀ i ∈ pre (coreList X F gt) k, Commute f.U (Zs i) := by
  rcases hp with ⟨P, hP, hBP, hSP⟩ | ⟨hBS, hpt⟩
  · have hne : (clip L P.iv).Nonempty := hf.ne.mono (clip_mono hBP)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (mem_regIn (L := L) hP hne)
    by_cases hjk : j < k
    · left
      exact (clip_mono hSP).trans ((guard_sub_pre hR hO j hj).trans (pre_mono (by omega)))
    · right
      intro i hi
      by_cases hiS : i ∈ clip L f.S
      · by_cases hiB : i ∈ clip L f.B
        · exfalso
          have hj' : j < (coreList X F gt).length := by simpa [coreList] using hj
          have hiB' : i ∈ ((coreList X F gt)[j]'hj').B := by
            rw [coreList_B]; exact clip_mono hBP hiB
          exact hjk ((mem_pre_iff_of_mem_B (coreList_disj hR) hj' hiB' k).1 hi)
        · exact hf.ctl i (Finset.mem_sdiff.2 ⟨hiS, hiB⟩)
      · exact commute_Zs_of_loc hf.loc hiS
  · by_cases hsub : clip L f.S ⊆ pre (coreList X F gt) k
    · exact Or.inl hsub
    · right
      obtain ⟨x, hxS, hxA⟩ := Finset.not_subset.1 hsub
      intro i hi
      have hiS : i ∉ clip L f.S := fun hiS => hxA (clip_pt_eq hpt hiS hxS ▸ hi)
      exact commute_Zs_of_loc hf.loc hiS

/-! ## The tables -/

theorem wtab_herm (hH : I1WHerm.HermSt X) (K : Finset (Fin L)) : star (wtab X K) = wtab X K := by
  unfold wtab
  rw [star_sum]
  exact Finset.sum_congr rfl fun j _ => hH.atom j

theorem wtab_offdiag (hC : I1VFrame.FC X) (K : Finset (Fin L)) {s t : Config L} (hst : s ≠ t) :
    wtab X K s t = 0 := by
  unfold wtab
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun j _ => hC j hst

theorem wtab_eq_diag (hC : I1VFrame.FC X) (hH : I1WHerm.HermSt X) (K : Finset (Fin L)) :
    wtab X K = diagonal fun z => (((wtab X K z z).re : ℝ) : ℂ) := by
  ext s t
  by_cases hst : s = t
  · subst hst
    rw [diagonal_apply_eq]
    have h := congrFun (congrFun (wtab_herm hH K) s) s
    rw [Matrix.star_apply] at h
    exact (Complex.conj_eq_iff_re.1 h).symm
  · rw [diagonal_apply_ne _ hst, wtab_offdiag hC K hst]

theorem eT_eq (k : ℕ) (hk : k < (regIn (L := L) F).length) (z : Config L) :
    eT X F k z = (wtab X (clip L ((regIn (L := L) F)[k]'hk).iv) z z).re := by
  unfold eT
  rw [List.getElem?_eq_getElem hk]

/-- The diagonal entries of an operator supported on `Y` depend on the configuration on `Y` only. -/
theorem loc_diag_entry {Y : Finset (Fin L)} {A : Op L} (h : Loc Y A) {z z' : Config L}
    (hzz : ∀ i ∈ Y, z i = z' i) : A z z = A z' z' := by
  have e : ov Yᶜ z z' = z := funext fun j => by
    by_cases hj : j ∈ Y
    · rw [ov_of_not_mem _ _ (by simpa using hj), hzz j hj]
    · rw [ov_of_mem _ _ (by simpa using hj)]
  have := h.entry_ov Yᶜ disjoint_compl_right z z' z' (fun _ _ => rfl)
  rw [e] at this
  exact this

end Reg

/-! ## F1 -/

/-- **Item F1** (statement of `DTDefs.frameRes_of`). -/
theorem frameRes_of' {X : State L} {F : PP.Reg} {gt : PP.Iv → ℝ × ℝ} (hfi : FrameInv X F)
    (hR : RegDisj F) (hO : RegOrd F) (hB : I1VFrame.FBf X F) (hC : I1VFrame.FC X)
    (hH : I1WHerm.HermSt X) (hTL : TabLoc X F) (hG : GapInv X F gt) :
    FrameRes (X.S : Op L) (coreList X F gt) (eT X F) := by
  have hlen : ∀ k, k < (coreList X F gt).length → k < (regIn (L := L) F).length :=
    fun k hk => by simpa [coreList] using hk
  refine ⟨X.S.2, coreList_disj hR, ?_, ?_, ?_, ?_, ?_⟩
  · -- free
    intro i hi
    refine I1VFrame.S_commute X fun c => hB c i fun P hP hiP => ?_
    have hP' := mem_regIn (L := L) hP ⟨i, hiP⟩
    simp only [freeL, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi (coreOfReg X gt P) (List.mem_map_of_mem hP') hiP
  · -- atom
    intro k _ s
    obtain ⟨l, e, hl, hord⟩ := hfi
    unfold preProj
    rw [e]
    exact atomic_of_factors l (fun f hf => (hl f hf).1) hord _
      (fun f hf => facClass hR hO (hl f hf).1 (hl f hf).2 k) s
  · -- K
    intro k hk
    rw [coreList_getElem]
    show tabSum X _ = _
    rw [tabSum_eq_phys_wtab, I1OpPhys.phys, wtab_eq_diag hC hH]
    congr 3
    funext z
    rw [eT_eq k (hlen k hk)]
  · -- dep
    intro k hk z z' hzz
    rw [eT_eq k (hlen k hk), eT_eq k (hlen k hk)]
    have hloc := hTL _ (List.getElem_mem (hlen k hk))
    rw [loc_diag_entry hloc fun i hi => hzz i (guard_sub_pre hR hO k (hlen k hk) hi)]
  · -- gap
    intro k hk hχ
    rw [coreList_getElem] at hχ ⊢
    have h := hG _ (List.getElem_mem (hlen k hk)) hχ
    refine ⟨h.1, fun z z' hzz hne => ?_⟩
    rw [eT_eq k (hlen k hk), eT_eq k (hlen k hk)]
    exact h.2 z z' hzz hne

end PX.DT.F1
