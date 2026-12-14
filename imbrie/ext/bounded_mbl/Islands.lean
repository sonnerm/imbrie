import imbrie.ext.bounded_mbl.SweepObservables
import imbrie.ext.bounded_mbl.WindowBasis
import imbrie.ext.weak_link.Cuts

/-! # Exact rotation of retained hopping islands in the interacting sweep -/

open MBL Matrix MBL.Imbrie MBL.LightCone
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- A cut leaves a frozen spin on each side of its Ising bond. The terminal
index in a mask never represents a physical hopping. -/
def islandCut (active : Finset (Fin L)) (j : ℕ) : Prop :=
  ∀ k ∈ active, k.val+1 < L → k.val+1 < j ∨ j+1 < k.val

def mobileSites (active : Finset (Fin L)) : Finset (Fin L) :=
  Finset.univ.filter fun i => ∃ k ∈ active, k.val+1 < L ∧ (i = k ∨ i.val = k.val+1)

private theorem frame_fixed (S : unitaryGroup (Config L) ℂ) {X : Op L}
    (h : Commute (S : Op L) X) : inEigenbasis S X = X := by
  rw [inEigenbasis,h.eq,Matrix.mul_assoc,show (S : Op L)*star (S : Op L) = 1 from
    Unitary.coe_mul_star_self S,mul_one]

private theorem frame_product (S V : unitaryGroup (Config L) ℂ) (A : Op L) :
    inEigenbasis (S*V) A = inEigenbasis S (inEigenbasis V A) := by
  simp only [inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]

/-- A partition into islands preserves any union of its blocks under the
simultaneous basis change. -/
def BlockClosed (c : Composition L) (Z : Finset (Fin L)) : Prop :=
  ∀ b, HeavyTail.blockSites c b ⊆ Z ∨ Disjoint (HeavyTail.blockSites c b) Z

private theorem disjoint_sites (c : Composition L) {b d : Fin c.length} (hne : b ≠ d) :
    Disjoint (HeavyTail.blockSites c b) (HeavyTail.blockSites c d) := by
  apply Finset.disjoint_left.mpr
  intro x hb hd
  exact hne ((Finset.mem_filter.mp hb).2.symm.trans (Finset.mem_filter.mp hd).2)

theorem block_closed (c : Composition L) (b : Fin c.length) :
    BlockClosed c (HeavyTail.blockSites c b) := by
  intro d
  by_cases h : d = b
  · exact Or.inl (h ▸ Finset.Subset.rfl)
  · exact Or.inr (disjoint_sites c h)

/-- Simultaneous ordered product of specified sector gates on disjoint blocks. -/
theorem rotate_block_product (c : Composition L) (A : Fin c.length → Op L) (D : Op L)
    (F : Finset (Fin L)) (hA : ∀ b, ControlledOn F (HeavyTail.blockSites c b) (A b))
    (hD : D.IsDiag) (fixed : ∀ (S : unitaryGroup (Config L) ℂ), FlipsIn F (S : Op L) → Commute (S : Op L) D)
    (S : Fin c.length → unitaryGroup (Config L) ℂ)
    (hS : ∀ b, ControlledOn F (HeavyTail.blockSites c b) (S b).val)
    (hd : ∀ b, (inEigenbasis (S b) (A b)).IsDiag) :
    let V := ((List.finRange c.length).map S).prod
    (inEigenbasis V ((∑ b, A b)+D)).IsDiag ∧
      (∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis V X)) ∧
      FlipsIn F V.val := by
  classical
  intro V
  have work (T : List (Fin c.length)) (nodup : T.Nodup) :
      let v := (T.map S).prod
      inEigenbasis v D=D ∧
      (∀ b, inEigenbasis v (A b)=if b∈T then inEigenbasis (S b) (A b) else A b) ∧
      (∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis v X)) ∧
      FlipsIn F v.val := by
    induction T with
    | nil => exact ⟨by simp [inEigenbasis],by simp [inEigenbasis],by simp [inEigenbasis],flipsIn_one _⟩
    | cons b T ih =>
      obtain ⟨hb,nt⟩ := List.nodup_cons.mp nodup
      obtain ⟨hV,hB,hZ,hF⟩ := ih nt
      refine ⟨by change inEigenbasis (S b * (T.map S).prod) D=D; rw [frame_product,hV,frame_fixed _ (fixed _ (hS b).flips)],?_,?_,(hS b).flips.mul hF⟩
      · intro d
        change inEigenbasis (S b * (T.map S).prod) (A d)=_
        rw [frame_product,hB]
        by_cases h : d=b
        · subst d; simp [hb]
        · have dis := disjoint_sites c (Ne.symm h)
          have keep {X : Op L} (hx : MFI.SupportedOn (HeavyTail.blockSites c d) X) :
              inEigenbasis (S b) X = X := frame_fixed _ (commute_of_fixed_disjoint dis
                (WeakLink.localize_eq_of_commute _ _ fun k hk P => ((hS b).support k hk P).symm)
                (WeakLink.localize_eq_of_commute _ _ fun k hk P => (hx k hk P).symm))
          by_cases hdT : d ∈ T
          · simpa only [List.mem_cons,h,hdT,or_true,ite_true] using
              keep (supported_conjugate (hS d).support (hA d).support (Or.inl Finset.Subset.rfl))
          · simpa only [List.mem_cons,h,hdT,or_false,ite_false] using keep (hA d).support
      · intro Z hc X hx
        change MFI.SupportedOn Z (inEigenbasis (S b * (T.map S).prod) X)
        rw [frame_product]
        exact supported_conjugate (hS b).support (hZ Z hc X hx) (hc b)
  have all := work (List.finRange c.length) (List.nodup_finRange _)
  simp only [List.mem_finRange,ite_true] at all
  obtain ⟨hV,hB,hZ,hF⟩ := all
  refine ⟨?_,hZ,hF⟩
  have eq : inEigenbasis V ((∑ b, A b)+D) = (∑ b, inEigenbasis V (A b))+D := by
    conv_rhs => rhs; rw [← hV]
    simp only [inEigenbasis,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul,V]
  rw [eq]; apply IsDiag.add _ hD
  intro s t ne; rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun b _ => by rw [hB]; exact hd b ne

theorem rotate_blocks (c : Composition L) (A : Fin c.length → Op L) (D : Op L)
    (F : Finset (Fin L)) (hA : ∀ b, ControlledOn F (HeavyTail.blockSites c b) (A b))
    (hH : ∀ b, (A b).IsHermitian) (hD : D.IsDiag)
    (fixed : ∀ (S : unitaryGroup (Config L) ℂ), FlipsIn F (S : Op L) → Commute (S : Op L) D) :
    ∃ V : unitaryGroup (Config L) ℂ, (inEigenbasis V ((∑ b, A b) + D)).IsDiag ∧
      ∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis V X) := by
  classical
  choose S hS hd using fun b => exists_controlled_diagonalizer (hA b) (hH b)
  have h := rotate_block_product c A D F hA hD fixed S hS hd
  exact ⟨_,h.1,h.2.1⟩

def islandBlockTerm (active : Finset (Fin L)) (J Δ : ℝ) (ω : Disorder) (o : ℕ)
    (c : Composition L) (b : Fin c.length) : Op L :=
  WeakLink.blockOp c b (boxHam 0 Δ ω (o+c.sizeUpTo b) (c.blocksFun b)) +
    ∑ k ∈ active.filter (fun k => c.index k=b), cutBond J 0 k

theorem island_block_data (active : Finset (Fin L)) (J Δ : ℝ) (ω : Disorder) (o : ℕ)
    (c : Composition L) (hc : ∀ j (h : j+1 < L),
      c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,h⟩ ↔ islandCut active j) :
    let A := islandBlockTerm active J Δ ω o c
    let F := mobileSites active
    let D := ∑ j, crossingZZ c Δ j
    partialHam J Δ ω o active = (∑ b, A b)+D ∧
      (∀ b, ControlledOn F (HeavyTail.blockSites c b) (A b)) ∧
      (∀ b, (A b).IsHermitian) ∧ D.IsDiag ∧
      (∀ S : unitaryGroup (Config L) ℂ, FlipsIn F (S : Op L) → Commute (S : Op L) D) := by
  classical
  dsimp only
  let F := mobileSites active
  let B (b : Fin c.length) := WeakLink.blockOp c b (boxHam 0 Δ ω (o+c.sizeUpTo b) (c.blocksFun b))
  let T (b : Fin c.length) := active.filter fun k => c.index k = b
  let A (b : Fin c.length) := B b + ∑ k ∈ T b, cutBond J 0 k
  let D := ∑ j, crossingZZ c Δ j
  have split : partialHam J Δ ω o active = (∑ b, A b) + D := by
    rw [partialHam,diagonal_box_decompose c]
    simp only [A,T,Finset.sum_add_distrib,Finset.sum_fiberwise,B,D]
    abel
  have hin {k : Fin L} (hk : k ∈ active) (h : k.val+1 < L) :
      c.index k = c.index ⟨k.val+1,h⟩ := by
    by_contra hh
    have := ((hc k.val h).mp hh) k hk h
    omega
  have diagB (b) : (B b).IsDiag := by
    simp only [B,boxHam_zero_diagonal,WeakLink.blockOp_diagonal]
    exact isDiag_diagonal _
  refine ⟨split,?_,?_,?_,?_⟩
  · intro b
    constructor
    · rintro s t ⟨i,hi,hst⟩
      have he : s ≠ t := fun e => hst (congrFun e i)
      change (B b + ∑ k ∈ T b, cutBond J 0 k) s t = 0
      rw [Matrix.add_apply,diagB b he,zero_add,Matrix.sum_apply]
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hp : k.val+1 < L
      · have hm (e : i = k ∨ i.val = k.val+1) : i ∈ F :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,(Finset.mem_filter.mp hk).1,hp,e⟩
        apply HeavyTail.apply_eq_zero_of_commute_z _ i _ s t hst
        simpa [cutBond,hp] using (hop_commute_site
          (fun e => hi (hm (Or.inl e.symm)))
          (show (⟨k.val+1,hp⟩ : Fin L) ≠ i from fun e => hi (hm (Or.inr (congrArg Fin.val e.symm))))
          (pauli 2)).smul_left (J : ℂ)
      · simp [cutBond,hp]
    · intro i hi P
      apply Commute.add_right
      · exact (HeavyTail.blockOp_commute_siteOp c b _ i P (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))).symm
      · apply Commute.sum_right
        intro k hk
        obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hk
        by_cases hp : k.val+1 < L
        · have hout : c.index i ≠ b := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
          have hx : k ≠ i := fun e => hout (e ▸ hb)
          have hy : (⟨k.val+1,hp⟩ : Fin L) ≠ i := fun e => hout (e ▸ (hin ha hp).symm.trans hb)
          simpa [cutBond,hp] using ((hop_commute_site hx hy P).smul_left (J : ℂ)).symm
        · simp [cutBond,hp]
  · intro b
    apply IsHermitian.add
    · change star (WeakLink.blockOp c b _) = _
      rw [HeavyTail.star_blockOp,(boxHam_isHermitian 0 Δ ω _ _).star_eq]
    · unfold IsHermitian
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun k _ => (cutBond_isHermitian J 0 k).eq
  · intro s t hst
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    unfold crossingZZ
    split_ifs
    · simp [zz,Anderson.siteOp_pauli_two,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_ne _ hst]
    all_goals rfl
  · intro S hS
    apply Commute.sum_right
    intro j _
    unfold crossingZZ
    split_ifs with hp hj
    · have cut := (hc j.val hp).mp hj
      have frozen (i : Fin L) (hi : i.val = j.val ∨ i.val = j.val+1) : i ∉ F := by
        intro hm
        obtain ⟨k,hk,hphys,he⟩ := (Finset.mem_filter.mp hm).2
        have := cut k hk hphys
        rcases he with rfl | he <;> omega
      have hz (i : Fin L) (hi : i.val = j.val ∨ i.val = j.val+1) :=
        HeavyTail.commute_z_of_apply (S : Op L) i (fun s t h => hS s t ⟨i,frozen i hi,h⟩)
      exact ((hz j (Or.inl rfl)).mul_right (hz ⟨j.val+1,hp⟩ (Or.inr rfl))).smul_right _
    all_goals exact Commute.zero_right _

/-- Every retained hopping is absorbed into an exact island basis. Crossing
Ising interactions remain diagonal because both boundary spins are frozen. -/
theorem partialHam_island_basis (active : Finset (Fin L)) (J Δ : ℝ) (ω : Disorder) (o : ℕ)
    (c : Composition L) (hc : ∀ j (h : j+1 < L),
      c.index ⟨j,by omega⟩ ≠ c.index ⟨j+1,h⟩ ↔ islandCut active j) :
    ∃ V : unitaryGroup (Config L) ℂ, (inEigenbasis V (partialHam J Δ ω o active)).IsDiag ∧
      ∀ Z, BlockClosed c Z → ∀ X, MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis V X) := by
  obtain ⟨eq,ha,hh,hd,hf⟩ := island_block_data active J Δ ω o c hc
  rw [eq]; exact rotate_blocks c _ _ _ ha hh hd hf

end BoundedMBL
