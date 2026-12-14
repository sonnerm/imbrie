import imbrie.ext.bounded_mbl.BareRankMoment
import imbrie.ext.bounded_mbl.BareBondPaths
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Private-hop rank for grouped bare XXZ energy gaps -/

open Matrix MBL
open scoped BigOperators
noncomputable section
namespace BoundedMBL.BareTreeRank

variable {ι : Type*} {L k : ℕ}

/-- Signed incidence of distinct labeled nearest-neighbour exchanges. -/
def incidence (bond : ι → Fin L) (sign : ι → ℤ) : Matrix ι (Fin (L+1)) ℤ :=
  fun h p => (if p=(bond h).castSucc then sign h else 0) -
    (if p=(bond h).succ then sign h else 0)

/-- Prescribe every signed field difference by integrating along the open chain.
Inactive bonds can receive arbitrary increments (here chosen zero). -/
theorem incidence_onto (bond : ι ↪ Fin L) (sign : ι → ℤ) (live : ∀ h, sign h≠0) :
    Function.Surjective ((incidence bond sign).map (Int.cast : ℤ → ℝ)).mulVec := by
  classical
  intro y
  let loc : ι ↪ ℕ := bond.trans Fin.valEmbedding
  let d := Function.extend loc (fun h => y h/(sign h:ℝ)) (fun _ => 0)
  refine ⟨fun p => -(∑ n ∈ Finset.range p.val, d n),funext fun h => ?_⟩
  simp only [Matrix.mulVec, dotProduct,Matrix.map_apply,incidence,Int.cast_sub,sub_mul,
    Finset.sum_sub_distrib]
  simp only [Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,Fin.val_castSucc,Fin.val_succ,Finset.sum_range_succ]
  change _ - _ * -(_ + d (loc h)) = _
  rw [show d (loc h)=y h/(sign h:ℝ) from loc.injective.extend_apply ..]
  field_simp [show (sign h:ℝ)≠0 by exact_mod_cast live h]
  ring

variable [Fintype ι]

/-- A denominator's pivot hop may appear in later (ancestor) groups.
Unselected numerator hops and overlapping spectator columns are free. -/
theorem group_onto (G : Matrix (Fin k) ι ℤ) (pivot : Fin k ↪ ι)
    (later : ∀ i j, i<j → G i (pivot j)=0) (live : ∀ i, G i (pivot i)≠0) :
    Function.Surjective (G.map (Int.cast : ℤ → ℝ)).mulVec := by
  classical
  let P : Matrix ι (Fin k) ℝ := fun h j => if h=pivot j then 1 else 0
  let A := G.map (Int.cast : ℤ → ℝ)
  have entry (i j) : (A*P) i j=(G i (pivot j):ℝ) := by
    rw [Matrix.mul_apply]; simp [A,P]
  have tri : (A*P).IsLowerTriangular := by
    intro i j lt
    rw [entry,later i j lt,Int.cast_zero]
  have unit : IsUnit (A*P).det := by
    rw [Matrix.det_of_isLowerTriangular _ tri,isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by rw [entry]; exact_mod_cast live i
  intro y
  obtain ⟨u,hu⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr ((A*P).isUnit_iff_isUnit_det.mpr unit) y
  exact ⟨P *ᵥ u,by rwa [Matrix.mulVec_mulVec]⟩

theorem grouped_rank (bond : ι ↪ Fin L) (sign : ι → ℤ) (active : ∀ h, sign h≠0)
    (G : Matrix (Fin k) ι ℤ) (pivot : Fin k ↪ ι)
    (later : ∀ i j, i<j → G i (pivot j)=0) (live : ∀ i, G i (pivot i)≠0) :
    Function.Surjective (fun x : Fin (L+1) → ℝ => fun i =>
      ∑ p, ((G*incidence bond sign) i p:ℝ)*x p) := by
  intro y
  obtain ⟨u,hu⟩ := group_onto G pivot later live y
  obtain ⟨x,hx⟩ := incidence_onto bond sign active u
  refine ⟨x,?_⟩
  change ((G*incidence bond sign).map (Int.cast : ℤ → ℝ)) *ᵥ x=y
  have prod := Matrix.map_mul (L := G) (M := incidence bond sign) (f := Int.castRingHom ℝ)
  exact (congrArg (fun M : Matrix (Fin k) (Fin (L+1)) ℝ => M *ᵥ x) prod).trans
    ((Matrix.mulVec_mulVec x _ _).symm.trans (by exact (congrArg (G.map (Int.cast : ℤ → ℝ)).mulVec hx).trans hu))


private def up (s : Config (L+1)) (p : Fin (L+1)) : ℤ := if s p=0 then 1 else 0

private theorem coefficient_eq (s t : Config (L+1)) (p : Fin (L+1)) :
    bareGapCoefficient s t p=up s p-up t p := by
  unfold bareGapCoefficient up
  generalize s p=a
  generalize t p=b
  fin_cases a <;> fin_cases b <;> decide

private theorem swap_row (b : Fin L) (s : Config (L+1)) (p : Fin (L+1)) :
    bareGapCoefficient s (BareBondPaths.swapLabel b s) p =
      (up s b.castSucc-up s b.succ)*
        ((if p=b.castSucc then 1 else 0)-(if p=b.succ then 1 else 0)) := by
  rw [coefficient_eq]
  by_cases h : p=b.castSucc
  · subst p; simp [up,BareBondPaths.swapLabel,show b.castSucc≠b.succ from fun e => (Nat.lt_succ_self b.val).ne (congrArg Fin.val e)]
  by_cases h' : p=b.succ
  · subst p; simp [up,BareBondPaths.swapLabel,h]
  simp [up,BareBondPaths.swapLabel,h,h',Equiv.swap_apply_of_ne_of_ne h h']

private theorem telescope {m : ℕ} (f : Fin (m+1) → ℤ) :
    f 0-f (Fin.last m)=∑ n : Fin m, (f n.castSucc-f n.succ) := by
  have a := Fin.sum_univ_succ f
  have b := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  omega

/-- Each group is an actual path of adjacent swaps. Its row records the
signed traversals of its bonds. A private move may reappear in ancestor
paths with either orientation. -/
theorem physical_endpoint_rank (bond : ι ↪ Fin L) (len : Fin k → ℕ)
    (visit : ∀ i, Fin (len i) ↪ ι) (walk : ∀ i, Fin (len i+1) → Config (L+1))
    (hops : ∀ i n, walk i n.succ=BareBondPaths.swapLabel (bond (visit i n)) (walk i n.castSucc))
    (pivot : Fin k ↪ ι) (mark : ∀ i, Fin (len i)) (marks : ∀ i, visit i (mark i)=pivot i)
    (privateHop : ∀ i j, i<j → ∀ n, visit i n≠pivot j)
    (active : ∀ i, walk i (mark i).castSucc (bond (pivot i)).castSucc ≠
      walk i (mark i).castSucc (bond (pivot i)).succ) :
    Function.Surjective (fun x : Fin (L+1) → ℝ => fun i =>
      ∑ p, (bareGapRows (fun a => walk a 0) (fun a => walk a (Fin.last (len a))) i p : ℝ)*x p) := by
  classical
  let sign (i) (n : Fin (len i)) := up (walk i n.castSucc) (bond (visit i n)).castSucc -
    up (walk i n.castSucc) (bond (visit i n)).succ
  let G : Matrix (Fin k) ι ℤ := fun i h => ∑ n, if visit i n=h then sign i n else 0
  have later i j (lt : i<j) : G i (pivot j)=0 := by simp [G,privateHop i j lt]
  have diag i : G i (pivot i)≠0 := by
    have uniq (n : Fin (len i)) : visit i n=pivot i ↔ n=mark i := by
      rw [← marks, (visit i).injective.eq_iff]
    simp only [G,uniq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,sign,marks,up]
    have ne := active i
    generalize walk i (mark i).castSucc (bond (pivot i)).castSucc=a at *
    generalize walk i (mark i).castSucc (bond (pivot i)).succ=b at *
    fin_cases a <;> fin_cases b <;> simp_all
  have rows : bareGapRows (fun a => walk a 0) (fun a => walk a (Fin.last (len a))) =
      G*incidence bond (fun _ => 1) := by
    ext i p
    change bareGapCoefficient _ _ _=_
    rw [coefficient_eq,telescope (fun n => up (walk i n) p),Matrix.mul_apply]
    simp only [G,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [← coefficient_eq,hops,swap_row]
    simp [incidence,sign,ite_mul]
  rw [rows]
  exact grouped_rank bond _ (by simp) G pivot later diag

end BoundedMBL.BareTreeRank
