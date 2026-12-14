import imbrie.CrowdedRun
import imbrie.RecordStageContexts

noncomputable section
open MBL Matrix
open scoped Classical
namespace ImbrieModel.CrowdedRun
open RecordStage RecordStage.Words
open Birth.Geometry (Ival)
open Birth.Records (Record Support)
variable {d : Setup} {L : ℕ} {o : ℤ}

structure Physical (o : ℤ) (skew : Bool) (x : Record L) : Prop where
  adjoint : ∀ w, star (x.expr w) = if skew then -x.expr w else x.expr w
  fixed : ∀ w s t (i : Fin L), o+i.val ∉ x.supp.flips → s i ≠ t i → x.expr w s t = 0
  buffer : ∀ i : Fin L, o+i.val ∈ x.supp.flips → ball i 1 ⊆ x.supp.ival.chainSites o L

theorem Occ.physical (x : Occ d L false) (u : Disorder) : Physical d.o false (x.record u) := by
  refine ⟨fun w => Prefix.regular_hermitian (x.term w),?_,?_⟩
  · intro w s t i out ne
    have outside : ¬ (x.term w).visit.Mem i.val := by
      rw [← (x.localAt u w).visit]
      intro h; apply out
      apply Finset.mem_Icc.mpr
      simp only [Prefix.Inventory.box,Ival.hi,Ival.Mem] at h ⊢
      constructor <;> omega
    have hf := (x.term w).inside i outside
    have bad : t ≠ s+(x.term w).flip := by
      rintro rfl; apply ne; simp [hf]
    simp [record,Prefix.Term.value,GraphRotation.op,bad]
  · intro i hi j hj
    have m := Finset.mem_Icc.mp hi
    have n := (Finset.mem_filter.mp hj).2
    apply buffered
    simp only [Prefix.Inventory.box,Ival.hi] at m
    unfold Prefix.InBuffer Ival.hi
    constructor <;> omega

private theorem includedSites {I J : Ival} (h : I ≤ J) :
    I.chainSites o L ⊆ J.chainSites o L := by
  intro i hi
  have m := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1.trans m.1,m.2.trans h.2⟩

theorem Stage.reads (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L) (w : Disorder) :
    ∀ C ∈ (principal s β k a x).bank, ReadsIn d.o C.supp.ival (fun j => ((C.expr w) j j).re) := by
  intro C h v t eq
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  exact congrArg Complex.re (diagonal_reads (z.support w) v t (fun i hi => eq i (Finset.mem_filter.mp hi).2))

theorem Stage.reset (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L) (w : Disorder) :
    (principal s β k a x).ResetLocal w := by
  let p := principal s β k a x
  intro l r
  let S := Finset.univ.filter (p.keep l r)
  have sub : p.inner.chainSites d.o L ⊆ S := by
    intro i hi
    obtain ⟨lo,hi⟩ := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr; refine ⟨Finset.mem_univ _,?_⟩
    change p.inner.lo-l ≤ d.o+i.val ∧ d.o+i.val ≤ p.inner.hi+r
    constructor <;> omega
  have H := entries_of_support (((off s β k a x).support w).mono sub)
  have lab (v : Config L) : ScaleRun.plusReset (p.keep l r) v = splice S v 0 := by
    funext i; simp [ScaleRun.plusReset,splice,S]
  ext v t
  change (if ∀ i, ¬p.keep l r i → v i = t i then _ else 0) = p.O.expr w v t
  by_cases eq : ∀ i, ¬p.keep l r i → v i = t i
  · rw [ite_eq_left eq,lab,lab]
    exact H.splice v t (by simpa [S] using eq) 0
  · rw [ite_eq_right eq]
    exact (H.zero v t (by simpa [S] using eq)).symm

private theorem diagHerm {A : Op L} (h : star A = A) : star (diagonal A.diag) = diagonal A.diag := by
  ext s t
  by_cases eq : s = t
  · subst t; simpa [Matrix.star_apply] using congrFun (congrFun h s) s
  · simp [Matrix.star_apply,eq,Ne.symm eq]

theorem Stage.physical_diag (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L)
    (hx : Physical d.o false x.data) : Physical d.o false (diag s β k a x).data := by
  refine ⟨fun w => diagHerm (hx.adjoint w),?_,?_⟩
  · intro w v t i _ ne
    exact diagonal_apply_ne _ (fun eq => ne (congrFun eq i))
  · intro i hi; exact False.elim (Finset.notMem_empty _ hi)

theorem Stage.physical_off (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L)
    (hx : Physical d.o false x.data) : Physical d.o false (off s β k a x).data := by
  refine ⟨?_,?_,hx.buffer⟩
  · intro w
    change star (x.data.expr w-diagonal (x.data.expr w).diag) = x.data.expr w-diagonal (x.data.expr w).diag
    rw [star_sub,hx.adjoint w,diagHerm (hx.adjoint w)]; rfl
  · intro w v t i hi ne
    change x.data.expr w v t-(diagonal _) v t = 0
    rw [hx.fixed w v t i hi ne,diagonal_apply_ne _ (fun eq => ne (congrFun eq i)),sub_zero]

theorem Stage.ports (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L)
    (hx : Physical d.o false x.data) (w : Disorder) : (principal s β k a x).Ports w := by
  refine ⟨reads s β k a x w,?_,hx.buffer⟩
  intro t v nz i ne
  by_contra out
  exact nz ((physical_off s β k a x hx).fixed w t v i out ne)

theorem Stage.inverse_residual (s : State d L) (β : ℝ) (k a : ℕ) (x : Word d.o L)
    (hx : Physical d.o false x.data) (hc : (principal s β k a x).crowded = true) (w : Disorder) :
    let p := principal s β k a x
    total w (gen s β k a x) = p.whole w ∧ p.R w = p.low w := by
  have h := ports s β k a x hx w
  have herm := (physical_off s β k a x hx).adjoint w
  exact ⟨(gen_eq s β k a x hc w).trans (Principal.crowded_inverse _ w hc h.locality h.correct herm),
    Principal.crowded_residual _ w hc h.locality h.correct herm⟩

end ImbrieModel.CrowdedRun
