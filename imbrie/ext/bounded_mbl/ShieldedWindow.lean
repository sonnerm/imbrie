import imbrie.ext.bounded_mbl.InitialScale
import imbrie.ext.bounded_mbl.PhysicalCut
import imbrie.ext.weak_link.Decompose

/-! # Rotation on a physical window with diagonal exterior interactions -/

open MBL Matrix
open WeakLink (blockOp)
open scoped Matrix.Norms.L2Operator

noncomputable section
namespace BoundedMBL

private theorem diagonal_chain_eq (L : ℕ) (f : ℕ → ℝ) (Δ : ℝ) :
    WeakLink.chainHam L (fun k a => if a = 2 then f k else 0)
      (fun _ => Δ) (fun _ a => if a = 2 then 1 else 0) = chainHam 0 Δ L f := by
  unfold WeakLink.chainHam chainHam
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [zz]

def crossingZZ {L : ℕ} (c : Composition L) (Δ : ℝ) (k : Fin L) : Op L :=
  if h : k.val+1 < L then
    if c.index k ≠ c.index ⟨k.val+1,h⟩ then (Δ : ℂ) • zz k ⟨k.val+1,h⟩ else 0
  else 0

theorem diagonal_box_decompose {L : ℕ} (c : Composition L) (Δ : ℝ) (ω : Disorder) (o : ℕ) :
    boxHam 0 Δ ω o L =
      (∑ b, blockOp c b (boxHam 0 Δ ω (o+c.sizeUpTo b) (c.blocksFun b))) + ∑ k, crossingZZ c Δ k := by
  let f := fun j => ω (o+j)
  have he := WeakLink.chainHam_decompose c (fun k a => if a = 2 then f k else 0)
    (fun _ => Δ) (fun _ a => if a = 2 then 1 else 0)
  rw [diagonal_chain_eq] at he
  refine he.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_) (Finset.sum_congr rfl fun k _ => ?_))
  · apply congrArg (blockOp c b)
    simpa only [boxHam, f, Nat.add_assoc] using
      diagonal_chain_eq (c.blocksFun b) (fun k => f (c.sizeUpTo b+k)) Δ
  · unfold WeakLink.bondTerm crossingZZ
    by_cases h : k.val+1 < L
    · simp [h, zz]
    · simp [h]

/-- Active spins have a neighbouring spectator before any physical boundary
interaction leaving the window. At the ends of the full chain none is needed. -/
def Shielded {L : ℕ} (c : Composition L) (b : Fin c.length) (F : Finset (Fin (c.blocksFun b))) : Prop :=
  ∀ x ∈ F, (0 < x.val ∨ c.sizeUpTo b = 0) ∧
    (x.val+1 < c.blocksFun b ∨ c.sizeUpTo b + c.blocksFun b = L)

private theorem commute_crossing {L : ℕ} (c : Composition L) (b : Fin c.length)
    {F : Finset (Fin (c.blocksFun b))} (hF : Shielded c b F) {U : Op (c.blocksFun b)}
    (hf : FlipsIn F U) (Δ : ℝ) (k : Fin L) : Commute (blockOp c b U) (crossingZZ c Δ k) := by
  unfold crossingZZ
  split_ifs with h hcross
  · let z : Fin L := ⟨k.val+1,h⟩
    let G := F.map (c.embedding b).toEmbedding
    have hgap : k ∉ G ∧ z ∉ G := by
      constructor
      · intro hk
        obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hk
        change c.embedding b x = k at he
        have hix := c.index_embedding b x
        rw [he] at hix
        have hv := congrArg Fin.val he
        rw [Composition.coe_embedding] at hv
        have hx' := (hF x hx).2
        apply hcross
        rw [hix, eq_comm, HeavyTail.index_eq_iff]
        dsimp [z]
        omega
      · intro hz
        obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hz
        change c.embedding b x = z at he
        have hiz := c.index_embedding b x
        rw [he] at hiz
        have hv := congrArg Fin.val he
        rw [Composition.coe_embedding] at hv
        change c.sizeUpTo b + x.val = k.val+1 at hv
        have hx' := (hF x hx).1
        apply hcross
        change c.index k = c.index z
        rw [hiz, HeavyTail.index_eq_iff]
        have := x.isLt
        omega
    have hflip := (controlled_blockOp c b F hf).flips
    have hz (j : Fin L) (hj : j ∉ G) : Commute (blockOp c b U) (siteOp j (pauli 2)) :=
      HeavyTail.commute_z_of_apply _ _ fun s t hst => hflip s t ⟨j,hj,hst⟩
    exact ((hz k hgap.1).mul_right (hz z hgap.2)).smul_right _
  all_goals exact Commute.zero_right _

/-- The complete diagonal background differs from the diagonal energy of a
shielded physical window by an operator commuting with its sector rotation. -/
theorem commute_exterior_diagonal {L : ℕ} (c : Composition L) (b : Fin c.length)
    {F : Finset (Fin (c.blocksFun b))} (hF : Shielded c b F) {U : Op (c.blocksFun b)}
    (hf : FlipsIn F U) (Δ : ℝ) (ω : Disorder) (o : ℕ) :
    Commute (blockOp c b U) (boxHam 0 Δ ω o L -
      blockOp c b (boxHam 0 Δ ω (o+c.sizeUpTo b) (c.blocksFun b))) := by
  rw [diagonal_box_decompose c, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b)]
  rw [show ∀ (A B C : Op L), A+B+C-A = B+C by intros; abel]
  exact (Commute.sum_right _ _ _ fun i hi => WeakLink.blockOp_commute c
    (Finset.ne_of_mem_erase hi).symm _ _).add_right
    (Commute.sum_right _ _ _ fun k _ => commute_crossing c b hF hf Δ k)

/-- A perturbation flipping only shielded spins can be diagonalized within the
window in the full interacting diagonal background. All gap and norm tests use
the physical window. `η` bounds the hopping removed from its gap comparison;
`v` bounds the perturbation actually being diagonalized. -/
theorem BoxSep.shielded_rotation {L : ℕ} (c : Composition L) (b : Fin c.length)
    {J Δ δ η v : ℝ} {ω : Disorder} {o : ℕ}
    (hbox : BoxSep J Δ ω (o+c.sizeUpTo b) (c.blocksFun b) δ)
    {F : Finset (Fin (c.blocksFun b))} (hF : Shielded c b F)
    (B : Op (c.blocksFun b)) (hB : B.IsHermitian) (hf : FlipsIn F B)
    (hδ : 0 < δ) (hhop : (c.blocksFun b-1 : ℕ) * (2*|J|) ≤ η) (hsmall : 4*η ≤ δ)
    (hv : ‖B‖ ≤ v) (hvδ : 8*v ≤ δ-2*η) :
    ∃ S : unitaryGroup (Config L) ℂ,
      ControlledOn (F.map (c.embedding b).toEmbedding) (HeavyTail.blockSites c b) (S : Op L) ∧
      ((S : Op L) * (boxHam 0 Δ ω o L + blockOp c b B) * star (S : Op L)).IsDiag ∧
      ‖(S : Op L)-1‖ ≤ 4*2^F.card*v/(δ-2*η) := by
  let D := boxHam 0 Δ ω (o+c.sizeUpTo b) (c.blocksFun b)
  have hd := boxHam_zero_diagonal Δ ω (o+c.sizeUpTo b) (c.blocksFun b)
  obtain ⟨U,hU,⟨d,hdiag⟩,hn⟩ := exists_sector_unitary F (bareEnergy Δ ω (o+c.sizeUpTo b) (c.blocksFun b))
    B hB hf (δ-2*η) v (by linarith) (fun s t hst _ => hbox.bare_gap hδ hhop hsmall s t hst) hv hvδ
  rw [← hd] at hdiag
  let S := HeavyTail.blockUnit c b U
  let E := boxHam 0 Δ ω o L - blockOp c b D
  have he : Commute (S : Op L) E := commute_exterior_diagonal c b hF hU Δ ω o
  have hde : E.IsDiag := by
    unfold E D
    rw [boxHam_zero_diagonal, hd, WeakLink.blockOp_diagonal]
    exact (isDiag_diagonal _).sub (isDiag_diagonal _)
  refine ⟨S, controlled_blockOp c b F hU, ?_, ?_⟩
  · have hsplit : boxHam 0 Δ ω o L + blockOp c b B = blockOp c b (D+B) + E := by
      rw [WeakLink.blockOp_add]; dsimp [E]; abel
    rw [hsplit, mul_add, add_mul, he.eq, Matrix.mul_assoc E,
      show (S : Op L)*star (S : Op L) = 1 from Unitary.coe_mul_star_self S, mul_one]
    refine IsDiag.add ?_ hde
    change (blockOp c b (U : Op _) * blockOp c b (D+B) * star (blockOp c b (U : Op _))).IsDiag
    rw [HeavyTail.star_blockOp, ← WeakLink.blockOp_mul, ← WeakLink.blockOp_mul, hdiag, WeakLink.blockOp_diagonal]
    exact isDiag_diagonal _
  · change ‖blockOp c b (U : Op _) - 1‖ ≤ _
    rw [← WeakLink.blockOp_one c b, ← HeavyTail.blockOp_sub]
    exact (HeavyTail.norm_blockOp_le c b _).trans hn

end BoundedMBL
