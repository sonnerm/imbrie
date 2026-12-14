import imbrie.QATestsPending
import imbrie.QATestsSeed

set_option autoImplicit false

noncomputable section

namespace QATests

open MBL ImbrieModel PX PX.SB PX.FC
open Birth.Geometry (Ival)

variable {L : ℕ}


/-- All grades on a hard interval punctured at a single soft seed.
The word built in the first layer is an actual live pending record of
the zero-clock roster. -/
theorem seed_pending (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (plus : Config L) (h1 : 2 ≤ P.a 1)
    (c : Fin L) (hc : μ c.val = false) (T : ℕ) (a : ℤ) (hT : 0 < T)
    (ha : 0 ≤ a) (hb : a+T < (L:ℤ)) (hl : a ≤ c.val) (hr : (c.val:ℤ) ≤ a + T)
    (hg : ∀ y : ℤ, a ≤ y → y ≤ a+T → y ≠ c.val → μ (0+y) = true)
    {d : ℕ} (hd : T+1 ≤ d) {I : Finset (Fin L)} (hi : buf (Ival.point c.val) ⊆ I) :
    PendingOn (fstartY P n μ ω 0 L plus) I d ((Partition.single L).meeting (buf ⟨a,T⟩)) := by
  have hK : 1 ≤ SB.K P := by unfold SB.K; omega
  obtain ⟨p,hp,he,hf⟩ := seed_family c hc T a hT ha hb hl hr hg hd (SB.K P) (SB.K P) hK
  change p ∈ sOrigsYm P μ 0 L at hp
  obtain ⟨r,hr'⟩ := List.get_of_mem hp
  subst p
  obtain ⟨i,hv,hdeg,hwt⟩ := hf
  let os := sOrigsYm P μ 0 L
  have hk : I1ZDefs.KeepZ (os.get r).seed := by
    change I1ZDefs.KeepZ ((sOrigsYm P μ 0 L).get r).seed
    rw [he]
    exact ⟨c,rfl⟩
  let q : I1YDefs.PendIdxY os := ⟨⟨r,⟨i,hk⟩⟩,ne_of_gt hwt⟩
  refine ⟨q,hdeg,?_,rfl,?_⟩
  · change (buf (((sOrigsYm P μ 0 L).get r).fam.term i).visit : Finset (Fin L)) =
      (Partition.single L).meeting (buf ⟨a,T⟩)
    rw [hv]
    exact (QULa.phys_meeting_single _).symm.trans (PX.phys_single _)
  · change buf ((sOrigsYm P μ 0 L).get r).seed.visit ⊆ I
    rw [he]
    exact hi

end QATests
