import imbrie.QRGLScl
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT2CatCode
import imbrie.I1ZRoster
import imbrie.I1YRoster

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QPT2Cat
open Birth.Geometry (Ival)

namespace QRGLScl.OriAux

variable {L : ℕ}

theorem buf_phys_nonempty (I : Ival) (y : Fin L) (hy : (y.val : ℤ) = I.lo) :
    ((Partition.single L).phys (SB.buf I)).Nonempty := by
  refine ⟨y, ?_⟩
  rw [Partition.mem_phys]
  have h1 : y ∈ (Partition.single L).cell (show Fin (Partition.single L).n from y) := by
    rw [Partition.single_cell]; exact Finset.mem_singleton_self _
  have : (Partition.single L).cellOf y = (show Fin (Partition.single L).n from y) :=
    (Partition.single L).cellOf_eq h1
  rw [this]
  show y ∈ SB.buf I
  unfold SB.buf Prefix.InBuffer
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have : I.lo ≤ I.hi := by unfold Ival.hi; omega
  omega

/-! ## The start: the visit of a family member contains the visit of its seed -/

open I1ZRoster I1YRoster PX.SB

/-- The members of a family have visits containing the seed's. -/
def Nest (p : ROrig L) : Prop := ∀ i : p.fam.idx, p.seed.visit ≤ (p.fam.term i).visit

theorem rLayer_visit (gs : List (RT L)) (xs : List (RT L)) (m : ℕ) :
    ∀ y ∈ rLayer gs xs m, ∃ x ∈ xs, x.visit ≤ y.visit := by
  induction m with
  | zero => intro y hy; exact ⟨y, hy, Ival.le_rfl' _⟩
  | succ m ih =>
    intro y hy
    simp only [rLayer, List.mem_flatMap] at hy
    obtain ⟨g, -, hy⟩ := hy
    simp only [rChildren, List.mem_flatMap] at hy
    obtain ⟨z, hz, hy⟩ := hy
    split_ifs at hy with hj
    · simp only [List.mem_singleton] at hy
      subst hy
      obtain ⟨x, hx, hxz⟩ := ih z hz
      exact ⟨x, hx, Ival.le_trans' hxz (Ival.right_le_hull _ _)⟩
    · simp at hy

theorem nest_pinit (mask : ℤ → Bool) (o : ℤ) : ∀ p ∈ rPinit mask o L, Nest p := by
  intro p hp
  simp only [rPinit, List.mem_map] at hp
  obtain ⟨x, -, rfl⟩ := hp
  intro i
  obtain ⟨_ | n, hi⟩ := i
  · exact Ival.le_rfl' _
  · exact absurd hi (by simp)

theorem nest_pstep (j : ℕ) (s : RState L) (ps : List (ROrig L)) (h : ∀ p ∈ ps, Nest p) :
    ∀ p ∈ yPstep j s ps, Nest p := by
  intro p hp
  simp only [yPstep, List.mem_append, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨x, -, rfl⟩
  · intro ⟨i, m, k⟩
    have h1 := h q hq i
    obtain ⟨x, hx, hxy⟩ := rLayer_visit (yGens j s) [q.fam.term i] m _ (List.get_mem _ _)
    simp only [List.mem_singleton] at hx
    subst hx
    exact Ival.le_trans' h1 hxy
  · intro ⟨m, k⟩
    obtain ⟨x', hx, hxy⟩ := rLayer_visit (yGens j s) [x] m _ (List.get_mem _ _)
    simp only [List.mem_singleton] at hx
    subst hx
    exact hxy

theorem nest_prun (N : ℕ) (mask : ℤ → Bool) (o : ℤ) (k : ℕ) :
    ∀ p ∈ yPrun (L := L) N mask o k, Nest p := by
  induction k with
  | zero => exact nest_pinit mask o
  | succ k ih => exact nest_pstep _ _ _ ih

theorem buf_phys_nonempty' (I J : Ival) (hJ : J ≤ I) (y : Fin L) (hy : (y.val : ℤ) = J.lo) :
    ((Partition.single L).phys (SB.buf I)).Nonempty := by
  refine ⟨y, ?_⟩
  rw [Partition.mem_phys]
  have h1 : y ∈ (Partition.single L).cell (show Fin (Partition.single L).n from y) := by
    rw [Partition.single_cell]; exact Finset.mem_singleton_self _
  have : (Partition.single L).cellOf y = (show Fin (Partition.single L).n from y) :=
    (Partition.single L).cellOf_eq h1
  rw [this]
  show y ∈ SB.buf I
  unfold SB.buf Prefix.InBuffer
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Ival.le_def] at hJ
  have : J.lo ≤ J.hi := by unfold Ival.hi; omega
  omega

theorem buf_mem (I : Ival) (y : Fin L) (hy : (y.val : ℤ) = I.lo) : y ∈ SB.buf I := by
  unfold SB.buf Prefix.InBuffer
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have : I.lo ≤ I.hi := by unfold Ival.hi; omega
  omega

/-- The nonemptiness invariant: every ordinary booking and pending base has a nonempty physical
interval, every pending record a nonempty origin interval. -/
structure NInv (Y : GState L) : Prop where
  ord : ∀ i, (Y.st.part.phys (Y.st.ord.entry i).book).Nonempty
  base : ∀ q, (Y.st.part.phys (Y.st.pend.entry q).base).Nonempty
  ori : ∀ q, (Y.ori q).I.Nonempty

theorem ninv_fstartY (P : Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) : NInv (FC.fstartY P n μ ω o L plus) := by
  refine ⟨fun i => ?_, fun q => ?_, fun q => ?_⟩
  · obtain ⟨y, hy⟩ := i.1.2
    exact buf_phys_nonempty _ y hy
  · obtain ⟨y, hy⟩ := q.1.2.2
    have hn := nest_prun (L := L) (K P) μ o (K P) _ (List.get_mem _ q.1.1) q.1.2.1
    exact buf_phys_nonempty' _ _ hn y hy
  · obtain ⟨y, hy⟩ := q.1.2.2
    exact ⟨y, buf_mem _ y hy⟩

/-! ## The pass -/

section Pass
variable (P : Params) (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)

theorem book_sub_sBook (s : FC.Seed P Y.st π lng) :
    (Y.st.ord.entry s.1.1).book ⊆ FC.sBook P Y.st π lng s := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ <;> simp only [FC.sBook]
  · exact subset_rfl
  · exact subset_rfl
  · exact subset_rfl
  · exact I1MSupp.book_sub_base' Y.st i
  · exact I1MSupp.book_sub_base' Y.st i

theorem book_sub_wBook (w : FC.Word P Y.st π lng) :
    (Y.st.ord.entry w.2.1.1.1.1).book ⊆ FC.wBook P Y.st π lng w :=
  (book_sub_sBook P Y π lng w.2.1.1).trans Finset.subset_union_left

theorem rword_sBook (w : FC.RWord P Y.st π lng) :
    FC.sBook P Y.st π lng w.1.2.1.1 = Weak.base Y.st w.1.2.1.1.1.1 := by
  obtain ⟨⟨m, ⟨⟨⟨⟨i, κ⟩, hv⟩, ws⟩, hw⟩⟩, hk⟩ := w
  cases κ <;> simp [PW.OrdKind] at hk <;> rfl

theorem ninv_cpassC (h : NInv Y) : NInv (FC.cpassC P Y π lng) := by
  have hb : ∀ i, (Y.st.part.phys (Weak.base Y.st i)).Nonempty := fun i =>
    (h.ord i).mono (Y.st.part.phys_mono (I1MSupp.book_sub_base' Y.st i))
  have hw : ∀ w : FC.Word P Y.st π lng, (Y.st.part.phys (FC.wBook P Y.st π lng w)).Nonempty :=
    fun w => (h.ord _).mono (Y.st.part.phys_mono (book_sub_wBook P Y π lng w))
  refine ⟨fun i => ?_, fun q => ?_, fun q => ?_⟩
  · rcases i with i | w
    · exact h.ord i.1
    · exact hw w.1
  · rcases q with ((q | i | w | w) | z)
    · exact h.base q
    · exact hb i.1
    · exact (hb _).mono (Y.st.part.phys_mono (by
        show Weak.base Y.st w.1.2.1.1.1.1 ⊆ FC.wBook P Y.st π lng w.1
        unfold FC.wBook
        rw [rword_sBook P Y π lng w]
        exact Finset.subset_union_left))
    · exact (h.base w.2.1.1).mono (Y.st.part.phys_mono Finset.subset_union_left)
    · exact (hb _).mono (Y.st.part.phys_mono Finset.subset_union_left)
  · rcases q with ((q | i | w | w) | z)
    · exact h.ori q
    · exact hb i.1
    · exact hb _
    · exact h.ori w.2.1.1
    · exact hb _

end Pass

/-! ## The step -/

theorem ninv_opStep (P : Params) (D : Diag L) (c : PP.StepCfg) (Z : GState L) (F : PP.Reg)
    (bs : List (PP.Iv × PP.Iv × PP.Iv)) (h : NInv Z) : NInv (I1OpStep.opStep P D c Z F bs).1 := by
  refine ⟨fun i => ?_, fun q => ?_, fun q => ?_⟩
  · rcases i with i | ⟨q, -, -⟩
    · exact (h.ord i).mono (Z.st.part.phys_subset_rebook _ _)
    · exact (h.base q).mono (Z.st.part.phys_subset_rebook _ _)
  · exact (h.base q.1).mono (Z.st.part.phys_subset_rebook _ _)
  · exact h.ori q.1

/-! ## The run -/

theorem ninv_runD (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (ω : Disorder) :
    ∀ k, NInv (QRM11L.runD T F γ L e c ω k).Y
  | 0 => by
    have := ninv_fstartY (WT F T.fp γ ω).P (F.n γ) (maskFn (Qu e) c) ω 0 (F.plus L)
    exact this
  | k + 1 => by
    have ih := ninv_runD T F γ L e c ω k
    exact ninv_opStep _ _ _ _ _ _ (ninv_cpassC _ _ _ _ ih)

end QRGLScl.OriAux

namespace QRGLScl

/-- **PEND-ORI**: every pending record of the completed run (zero or not) has a nonempty origin interval. -/
theorem pendOri (T : QPT2Cat.T2Par) (F : QPRun.RuleFam) (γ : ℝ) : QRGLScl.PendOriStmt T F γ := by
  intro L e c ω k q _
  exact (OriAux.ninv_cpassC _ _ _ _ (OriAux.ninv_runD T F γ L e c ω k)).ori q

end QRGLScl
