import imbrie.Prefix
import imbrie.PrefixWordBounds
import imbrie.BirthWitness

/-! Physical checks on the generators and the grade-selected output of the prefix. -/
noncomputable section
open MBL Matrix BoundedMBL.Interaction
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Prefix
open Birth.Stage (Cutoff Numerics)
open Birth.Geometry (Ival)
open Birth
variable {L : ℕ}

theorem inverse_value (χ : Cutoff) (n : Numerics) (ω : Disorder) (o : ℤ) (x : Regular L) :
    (invert χ n ω o x).value =
      Construction.diagonalInverse χ (cutoff n ω o x.visit) (bareEnergy ω o) x.value := by
  ext s t
  change (if t = s+x.flip then _ else 0) = (χ.fδ _ _ : ℂ) * (if t = s+x.flip then _ else 0)
  by_cases h : t = s+x.flip
  · subst t
    simp [invert,gap]
  · simp [h]

private theorem leaf_flip_ne (γ : ℝ) (ω : Disorder) (o : ℤ) (i : Fin L) : (leaf γ ω o i).flip ≠ 0 := by
  intro h
  have he := congrFun h i
  simp [leaf] at he

theorem mixed_first (χ : Cutoff) :
    let ω := Construction.mixed
    let n := Construction.num
    let s := initial 3 (Birth.Stage.hardMask n.τ0 ω) Construction.γ ω 0 2
    total (generators χ n ω 0 1 s) Construction.up Construction.down = 1/512 := by
  intro ω n s
  let x := leaf Construction.γ ω 0 (0 : Fin 2)
  have xs : s.regular = [x] := by
    simp [s,initial,leaves,List.ofFn_succ,ω,n,Birth.Stage.hardMask,Construction.num,
      Construction.mixed,transverse,leaf,Ival.point,x]
    norm_num
  have g : generators χ n ω 0 1 s = [invert χ n ω 0 (offPart x)] := by
    simp [generators,xs,select,x,leaf]
  rw [g,total_cons,total_nil,add_zero,inverse_value]
  have hp : (offPart x).value = flipTerm Construction.γ ω 0 0 := by
    simp [offPart,scale_value,leaf_flip_ne,x,leaf_value]
  rw [hp]
  exact (Construction.physicalEntry χ _ (Construction.data_valid χ)).2

def one : Disorder := (fun _ => 1,fun _ => 1,fun _ => 0)

def spinLabel : Config 1 ≃ Fin 2 where
  toFun s := s 0
  invFun b _ := b
  left_inv s := funext fun i => by have h : i = 0 := Subsingleton.elim ..; rw [h]
  right_inv _ := rfl

def spinMatrix := Matrix.reindexAlgEquiv ℂ ℂ spinLabel

private theorem spin_apply (M : Op 1) (i j : Fin 2) : spinMatrix M i j = M (fun _ => i) (fun _ => j) := rfl

abbrev spinLeaf (v : ℝ) := leaf v one 0 (0 : Fin 1)
abbrev spinOff (v : ℝ) := offPart (spinLeaf v)
abbrev spinDiag (v : ℝ) := diagonalPart (spinLeaf v)
abbrev spinGen (χ : Cutoff) (v : ℝ) := invert χ Construction.num one 0 (spinOff v)

private theorem spin_D (v : ℝ) : (spinDiag v).value = 0 := by
  simp [spinDiag,diagonalPart,scale_value,leaf_flip_ne]

private theorem spin_P (v : ℝ) : spinMatrix (spinOff v).value = (v : ℂ) • pauli 0 := by
  rw [spinOff,offPart,scale_value]
  simp only [leaf_flip_ne, ↓reduceIte,Complex.ofReal_one,one_smul,spinLeaf,leaf_value]
  ext i j
  rw [spin_apply]
  simp [flipTerm,one,transverse,siteOp]

private theorem oneCutoff (v : ℝ) : 0 < cutoff Construction.num one 0 (spinOff v).visit ∧
    cutoff Construction.num one 0 (spinOff v).visit ≤ 1 := by
  change 0 < cutoff Construction.num one 0 (Ival.point 0) ∧ _
  have h : cutoff Construction.num one 0 (Ival.point 0) = Real.sqrt 2 * (1/2) := by
    rw [cutoff,Construction.prefixFactor]
    norm_num [Birth.Records.radius,Ival.point,Ival.sites,Ival.hi,field,bond,transverse,one]
  change 0 < cutoff Construction.num one 0 (Ival.point 0) ∧ cutoff Construction.num one 0 (Ival.point 0) ≤ 1
  rw [h]
  constructor
  · positivity
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

private theorem spin_A (χ : Cutoff) (v : ℝ) :
    spinMatrix (spinGen χ v).value = ((v : ℂ)/2) • (pauli 2 * pauli 0) := by
  let δ := cutoff Construction.num one 0 (spinOff v).visit
  have hd := oneCutoff v
  have ha : χ.fδ δ 2 = 1/2 := by
    rw [Cutoff.fδ, χ.one]
    rw [abs_of_nonneg (div_nonneg (by norm_num) hd.1.le),le_div_iff₀ hd.1]
    linarith [hd.2]
  have hb : χ.fδ δ (-2) = -(1/2) := by
    simp only [Cutoff.fδ,neg_div,χ.even,div_neg]
    exact congrArg Neg.neg ha
  ext i j
  rw [spinGen,inverse_value,spin_apply]
  change (χ.fδ δ _ : ℂ) * (spinOff v).value _ _ = _
  have entry := congrFun (congrFun (spin_P v) i) j
  rw [spin_apply] at entry
  rw [entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [bareEnergy,one,field,bond,spinSign,pauli,Matrix.mul_apply,Fin.sum_univ_two,ha,hb] <;> ring

private theorem spin_ad (A X : Op 1) :
    spinMatrix (ad A X) = spinMatrix A * spinMatrix X - spinMatrix X * spinMatrix A := by
  simp [ad_apply]

private def spinWords (χ : Cutoff) (v : ℝ) :=
  correction [spinGen χ v] [spinOff v] [spinDiag v]

private theorem spin_layers (χ : Cutoff) (v : ℝ) :
    spinMatrix (total (spinWords χ v 0)) = ((v : ℂ)^2/2) • pauli 2 ∧
    spinMatrix (total (spinWords χ v 1)) = (-(v : ℂ)^3/3) • pauli 0 := by
  have pow_two (A X : Op 1) : (ad A ^ 2) X = ad A (ad A X) := rfl
  have h := Witness.spinCoefficients (v : ℂ)
  constructor
  · simp [spinWords,correction,scaled_total,layer_total,spin_D,spin_ad,spin_A,spin_P,Nat.factorial]
    convert h.1 using 2 <;> norm_num
  · simp [spinWords,correction,scaled_total,layer_total,spin_D,pow_two,spin_ad,spin_A,spin_P,Nat.factorial]
    convert h.2.1 using 2 <;> norm_num

theorem layer_degree (gs : List (Generator L)) (xs : List (Regular L)) (j d : ℕ)
    (hg : ∀ g ∈ gs, g.degree = j) (hx : ∀ x ∈ xs, x.degree = d) (k : ℕ) :
    ∀ y ∈ layer gs xs k, y.degree = k*j+d := by
  induction k with
  | zero => simpa [layer] using hx
  | succ k ih =>
    intro y hy
    obtain ⟨g,hm,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨x,hm',hy⟩ := List.mem_flatMap.mp hy
    split at hy
    · obtain rfl := List.mem_singleton.mp hy
      change g.degree+x.degree = _
      rw [hg g hm,ih x hm',Nat.succ_mul]
      omega
    · contradiction

private theorem spin_grade (χ : Cutoff) (v : ℝ) (k : ℕ) :
    ∀ x ∈ spinWords χ v k, x.degree = k+2 := by
  have hg : ∀ g ∈ [spinGen χ v], g.degree = 1 := by simp [spinGen,invert,spinOff,offPart,scale,spinLeaf,leaf]
  have aux (y : Regular 1) (h : y.degree = 1) (c : ℝ) :
      ∀ x ∈ (layer [spinGen χ v] [y] (k+1)).map (scale c), x.degree = k+2 := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    simpa [scale] using layer_degree _ _ 1 1 hg (by simpa using h) (k+1) z hz
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact aux (spinOff v) rfl _ _ h
  · exact aux (spinDiag v) rfl _ _ h

/-- Grade projections of the actual regular bank after step one on a single hard spin. -/
theorem oneSpinCoefficients (χ : Cutoff) (v : ℝ) :
    let s := run χ Construction.num 2 (Birth.Stage.hardMask Construction.num.τ0 one) v one 0 1 1
    spinMatrix (total (s.regular.filter (select 2))) = ((v : ℂ)^2/2) • pauli 2 ∧
      spinMatrix (total (s.regular.filter (select 3))) = (-(v : ℂ)^3/3) • pauli 0 := by
  intro s
  have mask : Birth.Stage.hardMask Construction.num.τ0 one 0 = true := by
    norm_num [Birth.Stage.hardMask,Construction.num,one,transverse]
  have bank : s.regular = spinWords χ v 0 ++ spinWords χ v 1 := by
    simp [s,run,advance,generators,select,finiteWords,List.range_succ,spinWords,
      spinLeaf,spinGen,spinDiag,spinOff,initial,leaves,List.ofFn_succ,leaf,Ival.point,mask]
  have same (k : ℕ) : (spinWords χ v k).filter (select (k+2)) = spinWords χ v k :=
    List.filter_eq_self.mpr fun x hx => by simp [select,spin_grade χ v k x hx]
  have diff (k j : ℕ) (h : k+2 ≠ j) : (spinWords χ v k).filter (select j) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simp [select,spin_grade χ v k x hx,h]
  rw [bank,List.filter_append,List.filter_append,same 0,same 1,
    diff 1 2 (by decide),diff 0 3 (by decide),List.append_nil,List.nil_append]
  exact spin_layers χ v

end ImbrieModel.Prefix
