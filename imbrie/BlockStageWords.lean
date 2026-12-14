import imbrie.BlockStageSpectral
import imbrie.Prefix

/-! Graded, occurrence-indexed physical-matrix BCH words after a birth. -/
noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.BlockStage
open BoundedMBL.Interaction (ad ad_apply)
open GraphRotation.ConnectorGraded.Exact (defectSum bch_defect)
open Prefix (conjugate)
variable {L : ℕ}

/-- A path starts at a carried or selected occurrence. The outermost generator index comes first. -/
structure Word (L : ℕ) where
  root : ℕ
  path : List ℕ
  degree : ℕ
  value : Op L

def sumWords (xs : List (Word L)) := (xs.map Word.value).sum
theorem sum_append (xs ys : List (Word L)) : sumWords (xs++ys) = sumWords xs+sumWords ys := by simp [sumWords]
theorem sum_change (f : Word L → Op L) (xs : List (Word L)) :
    sumWords (xs.map fun x => {x with value := f x}) = (xs.map f).sum := by simp [sumWords,List.map_map,Function.comp_def]

def bracket (g x : Word L) : Word L :=
  ⟨x.root,g.root :: x.path,g.degree+x.degree,ad g.value x.value⟩
def layer (gs xs : List (Word L)) : ℕ → List (Word L)
  | 0 => xs
  | k+1 => gs.flatMap fun g => (layer gs xs k).map (bracket g)

private theorem sum_bracket (g : Word L) (xs : List (Word L)) :
    sumWords (xs.map (bracket g)) = ad g.value (sumWords xs) := by
  induction xs with
  | nil => simp [sumWords]
  | cons x xs ih =>
    change (ad g.value x.value) + sumWords (xs.map _) = ad g.value (x.value + sumWords xs)
    rw [ih,map_add]

private theorem sum_attach (gs xs : List (Word L)) :
    sumWords (gs.flatMap fun g => xs.map (bracket g)) = ad (sumWords gs) (sumWords xs) := by
  induction gs with
  | nil => simp [sumWords,ad_apply]
  | cons g gs ih =>
    rw [List.flatMap_cons,sum_append,sum_bracket,ih]
    change _ = ad (g.value+sumWords gs) _
    simp [ad_apply,add_mul,mul_add]; abel

theorem layer_sum (gs xs : List (Word L)) (k : ℕ) :
    sumWords (layer gs xs k) = (ad (sumWords gs)^k) (sumWords xs) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [layer,sum_attach,ih,pow_succ']; rfl

def weighted (c : ℂ) (xs : List (Word L)) := xs.map fun x => {x with value := c • x.value}
theorem weighted_sum (c : ℂ) (xs : List (Word L)) : sumWords (weighted c xs) = c • sumWords xs := by
  induction xs with
  | nil => simp [weighted,sumWords]
  | cons x xs ih =>
    change c • x.value + sumWords (weighted c xs) = c • (x.value+sumWords xs)
    rw [ih,smul_add]

def correction (gs O ordinary : List (Word L)) (k : ℕ) :=
  weighted (((k+1 : ℕ) : ℂ)/((k+2).factorial : ℂ)) (layer gs O (k+1)) ++
    weighted (((k+1).factorial : ℂ)⁻¹) (layer gs ordinary (k+1))

theorem correction_sum (gs O ordinary : List (Word L)) (E : Op L) :
    let A := sumWords gs
    let P := sumWords O
    let V := sumWords ordinary
    HasSum (fun k => sumWords (correction gs O ordinary k))
      (conjugate A (E+P+V) - (E+V) - defectSum A (ad A E+P)) := by
  intro A P V
  apply (bch_defect A E P V).congr_fun
  intro k
  simp [correction,sum_append,weighted_sum,layer_sum,A,P,V]

theorem layer_grade (gs xs : List (Word L)) (p a : ℕ)
    (hg : ∀ g ∈ gs, p ≤ g.degree) (hx : ∀ x ∈ xs, a ≤ x.degree) (k : ℕ) :
    ∀ x ∈ layer gs xs k, a+k*p ≤ x.degree := by
  induction k with
  | zero => simpa [layer] using hx
  | succ k ih =>
    intro x h
    obtain ⟨g,gm,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,ym,rfl⟩ := List.mem_map.mp h
    change a+(k+1)*p ≤ g.degree+y.degree
    have := ih y ym
    have := hg g gm
    rw [Nat.succ_mul]
    omega

/-- Operator form of displays 13–15, with arbitrary closed high and old pending parts. -/
theorem grouped_step (A E O D carry high pending corr fresh : Op L)
    (words : corr = conjugate A (E+O+(D+carry)) - (E+(D+carry)) - defectSum A (ad A E+O))
    (origins : fresh = defectSum A (ad A E+O)) :
    conjugate A (E+(D+O)+(carry+high)+pending) =
      (E+D) + (carry+corr+conjugate A high) + (fresh+conjugate A pending) := by
  have eq := transported_step A E O (D+carry) high pending (E+(D+O)+(carry+high)+pending) corr (by abel) words
  change conjugate A _ = _ at eq
  rw [eq,origins]
  unfold act conjugate
  abel

end ImbrieModel.BlockStage
