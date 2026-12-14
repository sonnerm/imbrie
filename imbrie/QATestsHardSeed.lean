import imbrie.QATestsPending
import imbrie.QATestsSeed
import imbrie.I1YRoster
import imbrie.I1ZRoster
import imbrie.QRCol0Roster

set_option autoImplicit false

noncomputable section

namespace QATests

open MBL ImbrieModel PX PX.SB PX.FC
open Birth.Geometry (Ival)
open I1ZRoster I1YRoster QRCol0

variable {L : ℕ} {μ : ℤ → Bool}

/-- A hard anchor can also start a pending family. The first generator
already has a pending integral, so every length including a singleton
is possible. -/
theorem hard_family (c : Fin L) (hc : μ c.val = true) (T : ℕ) (a : ℤ)
    (ha : 0 ≤ a) (hb : a+T < (L:ℤ)) (hl : a ≤ c.val) (hr : (c.val:ℤ) ≤ a + T)
    (hg : ∀ y : ℤ, a ≤ y → y ≤ a+T → μ (0+y) = true)
    {d : ℕ} (hd : T+1 ≤ d) (N k : ℕ) (hk : 1 ≤ k) :
    ∃ p ∈ yPrun N μ 0 L k, p.seed = rLeaf c ∧
      ∃ i, Live (⟨a,T⟩ : Ival) d (p.fam.term i) := by
  induction k,hk using Nat.le_induction with
  | base =>
    let gs := yGens 1 (rInitial μ 0 L)
    let p' : ROrig L := ⟨1,rLeaf c,RFam.integral gs (rLeaf c)⟩
    have hleaf : rLeaf c ∈ gs := leaf_mem_gens1 c (by rwa [zero_add])
    have hz : ∃ z ∈ rLayer gs [rLeaf c] (d-1), Live (⟨a,T⟩ : Ival) d z := by
      by_cases hT : 0 < T
      · exact seed_word c T a hT ha hb hl hr (fun y u v _ => hg y u v) hd
      have h0 : T = 0 := by omega
      have he : a = (c.val : ℤ) := by omega
      subst a T
      have hx : ∀ k, ∃ z ∈ rLayer gs [rLeaf c] k, Live (Ival.point c.val) (k+1) z := by
        intro k
        induction k with
        | zero => exact ⟨rLeaf c,List.mem_singleton_self _,leaf_live c⟩
        | succ k ih =>
          exact grow_word ih ⟨rLeaf c,hleaf,leaf_live c⟩ (joins_pad _ 0) (QULa.hull_point _)
      have h := hx (d-1)
      rw [show d-1+1 = d by omega] at h
      exact h
    obtain ⟨z,hz,hv,hdeg,hwt⟩ := hz
    obtain ⟨i,hi⟩ := List.get_of_mem hz
    refine ⟨p',List.mem_append_right _ (List.mem_map.mpr ⟨rLeaf c,hleaf,rfl⟩),rfl,⟨d-1,i⟩,?_⟩
    change Live _ d (rScale (((d-1+1).factorial:ℚ)⁻¹)
      ((rLayer gs [rLeaf c] (d-1)).get i))
    rw [hi]
    exact ⟨hv,hdeg,by change 0 < _ * z.wt; positivity⟩
  | succ k _ ih =>
    obtain ⟨p,hp,he,i,hx⟩ := ih
    let gs := yGens (k+1) (yRun N μ 0 L k)
    let p' : ROrig L := {p with fam := p.fam.rotate gs}
    refine ⟨p',List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩),he,⟨i,0,⟨0,by simp [rLayer]⟩⟩,?_⟩
    change Live _ d (rScale (((0:ℕ).factorial:ℚ)⁻¹)
      ((rLayer gs [p.fam.term i] 0).get ⟨0,by simp [rLayer]⟩))
    simp only [rLayer,List.get_eq_getElem,List.getElem_cons_zero,Nat.factorial_zero,Nat.cast_one,
      inv_one,rScale,one_mul]
    exact hx

theorem hard_seed_pending (P : PX.Params) (n : Birth.Stage.Numerics) (μ : ℤ → Bool)
    (ω : Disorder) (plus : Config L) (h1 : 2 ≤ P.a 1)
    (c : Fin L) (hc : μ c.val = true) (T : ℕ) (a : ℤ)
    (ha : 0 ≤ a) (hb : a+T < (L:ℤ)) (hl : a ≤ c.val) (hr : (c.val:ℤ) ≤ a + T)
    (hg : ∀ y : ℤ, a ≤ y → y ≤ a+T → μ (0+y) = true)
    {d : ℕ} (hd : T+1 ≤ d) {I : Finset (Fin L)} (hi : buf (Ival.point c.val) ⊆ I) :
    PendingOn (fstartY P n μ ω 0 L plus) I d ((Partition.single L).meeting (buf ⟨a,T⟩)) := by
  have hK : 1 ≤ SB.K P := by unfold SB.K; omega
  obtain ⟨p,hp,he,hf⟩ := hard_family c hc T a ha hb hl hr hg hd (SB.K P) (SB.K P) hK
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
