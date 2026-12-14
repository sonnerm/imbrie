import imbrie.RunFirstBirth

/-! Exact rational evaluation of ordinary one-spin sectors. X and Z are the two regular
directions, ZX is the skew direction. Zero occurrences retain their mask and grade. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun.Spin
open Prefix
open Birth.Geometry (Ival)

structure Atom where
  degree : ℕ
  positive : 0 < degree
  flip : Fin 2
  coeff : ℚ
  deriving DecidableEq

def up : Config 1 := fun _ => 0
def down : Config 1 := fun _ => 1

def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

def row (skew : Bool) (a : Atom) (s : Config 1) : ℝ :=
  if skew then (if a.flip = 0 then 0 else sign (s 0)*a.coeff)
  else if a.flip = 0 then sign (s 0)*a.coeff else a.coeff

def encode (skew : Bool) (a : Atom) : Term 1 skew where
  degree := a.degree
  positive := a.positive
  visit := Ival.point 0
  flip := fun _ => a.flip
  row := row skew a
  inside i h := False.elim (h (by fin_cases i; simp [Ival.point,Ival.Mem,Ival.hi]))
  reads s t h := by
    have e := h 0 (by simp [InBuffer,Ival.point,Ival.hi])
    simp [row,e]
  paired s := by
    rcases a with ⟨d,hd,f,c⟩
    cases skew <;> fin_cases f <;> generalize h : s 0 = i <;> fin_cases i <;> simp [row,sign,h]

private theorem same {b : Bool} {x y : Term 1 b} (d : x.degree = y.degree) (v : x.visit = y.visit)
    (f : x.flip = y.flip) (rows : ∀ s, x.row s = y.row s) : x = y := by
  have eq := funext rows
  cases x; cases y; congr

def scaleQ (c : ℚ) (a : Atom) : Atom := {a with coeff := c*a.coeff}
def diagQ (a : Atom) := scaleQ (if a.flip = 0 then 1 else 0) a
def offQ (a : Atom) := scaleQ (if a.flip = 0 then 0 else 1) a

theorem encode_scale (c : ℚ) (x : Atom) : scale (c:ℝ) (encode false x) = encode false (scaleQ c x) := by
  refine same rfl rfl rfl fun s => ?_
  by_cases h : x.flip = 0 <;> simp [scale,encode,row,scaleQ,h]
  ring

theorem encode_parts (x : Atom) : diagonalPart (encode false x) = encode false (diagQ x) ∧
    Prefix.offPart (encode false x) = encode false (offQ x) := by
  have he : (encode false x).flip = 0 ↔ x.flip = 0 := ⟨fun h => congrFun h 0,fun h => by simp [encode,h]; rfl⟩
  by_cases h : x.flip = 0 <;> simp [diagonalPart,Prefix.offPart,diagQ,offQ,he,h,← encode_scale]

def commQ (g x : Atom) : Atom :=
  ⟨g.degree+x.degree,Nat.add_pos_left g.positive _,g.flip+x.flip,
    if g.flip = 0 then 0 else (if x.flip = 0 then -2 else 2)*g.coeff*x.coeff⟩

theorem encode_comm (g x : Atom) :
    bracket (encode true g) (encode false x) = encode false (commQ g x) := by
  refine same rfl (show (Ival.point 0).hull (Ival.point 0) = Ival.point 0 by decide) rfl fun s => ?_
  rcases g with ⟨gd,hg,gf,gc⟩
  rcases x with ⟨xd,hx,xf,xc⟩
  fin_cases gf <;> fin_cases xf <;> generalize h : s 0 = i <;> fin_cases i <;>
    norm_num [bracket,encode,commQ,row,sign,h,Fin.reduceAdd] <;> ring

def layerQ (G X : List Atom) : ℕ → List Atom
  | 0 => X
  | k+1 => G.flatMap fun g => (layerQ G X k).map (commQ g)

theorem encode_layer (G X : List Atom) (k : ℕ) :
    layer (G.map (encode true)) (X.map (encode false)) k = (layerQ G X k).map (encode false) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [layer,layerQ,ih,children,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,
      show ∀ g x : Atom, Joins (encode true g).visit (encode false x).visit by
        intro g x; simp [encode,Joins,Ival.point,Ival.hi],encode_comm]
    simp only [List.map_eq_flatMap]

def corrQ (G P X : List Atom) (k : ℕ) :=
  ((layerQ G P (k+1)).map (scaleQ ((k+1 : ℕ)/((k+2).factorial : ℚ)))) ++
    (layerQ G X (k+1)).map (scaleQ ((k+1).factorial : ℚ)⁻¹)

theorem encode_corr (G P X : List Atom) (k : ℕ) :
    correction (G.map (encode true)) (P.map (encode false)) (X.map (encode false)) k =
      (corrQ G P X k).map (encode false) := by
  simp [correction,corrQ,encode_layer,List.map_map,Function.comp_def,← encode_scale]

def expQ (integral : Bool) (G X : List Atom) (k : ℕ) :=
  (layerQ G X k).map (scaleQ (if integral then ((k+1).factorial : ℚ)⁻¹ else (k.factorial : ℚ)⁻¹))

theorem encode_exp (b : Bool) (G X : List Atom) (k : ℕ) :
    expansion b (G.map (encode true)) (X.map (encode false)) k = (expQ b G X k).map (encode false) := by
  cases b <;> simp [expansion,expQ,factorialWeight,encode_layer,List.map_map,Function.comp_def,← encode_scale]

def genQ (p : ℕ) (c : ℚ) (a : Atom) : Atom :=
  ⟨max 1 p,by omega,a.flip,if a.flip = 0 then 0 else c*a.coeff⟩

def rawQ (h c : ℚ) (x : Atom) := scaleQ (if x.flip = 0 then 1 else 1-2*h*c) x

def energies (h : ℚ) (s : Config 1) : ℝ := sign (s 0)*h

theorem encode_inverse (χ : Birth.Stage.Cutoff) (r : ℝ) (h c : ℚ) (p : ℕ)
    (hf : χ.fδ r (2*h) = c) (a : Atom) :
    fullInverse χ r (energies h) p (encode false a) = encode true (genQ p c a) := by
  have neg : χ.fδ r (-(2*h)) = -c := by
    rw [← hf]; simp only [Birth.Stage.Cutoff.fδ,neg_div,χ.even,div_neg]
  have z : χ.fδ r 0 = 0 := by simp [Birth.Stage.Cutoff.fδ]
  have neg' : χ.fδ r (-(h:ℝ)-h) = -c := by convert neg using 2; ring
  refine same rfl rfl rfl fun s => ?_
  rcases a with ⟨d,hd,f,v⟩
  fin_cases f <;> generalize he : s 0 = i <;> fin_cases i <;>
    simp [fullInverse,encode,row,genQ,energies,sign,he,z,sub_neg_eq_add,← two_mul,hf,neg',Fin.reduceAdd]

theorem encode_raw (χ : Birth.Stage.Cutoff) (r : ℝ) (h c : ℚ)
    (hf : χ.fδ r (2*h) = c) (a : Atom) :
    rawRegular χ r (energies h) (encode false a) = encode false (rawQ h c a) := by
  refine same rfl rfl rfl fun s => ?_
  simp only [rawRegular,encode_inverse χ r h c 1 hf]
  rcases a with ⟨d,hd,f,v⟩
  fin_cases f <;> generalize he : s 0 = i <;> fin_cases i <;>
    norm_num [encode,row,rawQ,energies,sign,he,genQ,scaleQ,Fin.reduceAdd] <;> ring

def entryQ (a : Atom) (s t : Fin 2) : ℚ :=
  if t = s+a.flip then (if a.flip = 0 ∧ s ≠ 0 then -a.coeff else a.coeff) else 0

theorem encode_entry (a : Atom) (s t : Config 1) :
    (encode false a).value s t = (entryQ a (s 0) (t 0) : ℂ) := by
  have eq : t = s + (fun _ => a.flip) ↔ t 0 = s 0 + a.flip := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; have h0 : i = 0 := Subsingleton.elim ..; subst i; exact h
  change (if t = s + (fun _ => a.flip) then ((row false a s : ℝ) : ℂ) else 0) = _
  simp only [eq]
  by_cases h : t 0 = s 0+a.flip <;> simp only [entryQ,h,ite_true,ite_false]
  · by_cases hf : a.flip = 0 <;> by_cases hz : s 0 = 0 <;> simp [row,hf,hz,sign]
  · simp

theorem total_entry (xs : List Atom) (s t : Config 1) :
    total (xs.map (encode false)) s t = ((xs.map fun a => entryQ a (s 0) (t 0)).sum : ℚ) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,encode_entry]

end ImbrieModel.RegularRun.Spin
