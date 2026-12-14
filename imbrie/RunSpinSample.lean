import imbrie.RunSpinReplay

noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun.Spin.Sample
open Prefix
open RegularRun.Spin
open Birth.Stage (Cutoff hardMask)
open Birth.Geometry (Ival)

def χ : Cutoff where
  χ t := (Real.smoothTransition (t^2-1) + Real.smoothTransition (t^2-3))/2
  smooth := by fun_prop
  even t := by simp
  zero t h := by
    have hs := sq_abs t
    have hn := abs_nonneg t
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith : t^2-1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by nlinarith : t^2-3 ≤ 0)]
    norm_num
  one t h := by
    have hs := sq_abs t
    rw [Real.smoothTransition.one_of_one_le (by nlinarith : 1 ≤ t^2-1),
      Real.smoothTransition.one_of_one_le (by nlinarith : 1 ≤ t^2-3)]
    norm_num

abbrev num := Birth.Construction.num
abbrev γ := Birth.Construction.γ
def ω : Disorder := (fun z => if z = 0 then 5/16 else 0,fun z => if z = 0 then 3/4 else 0,fun _ => 0)
def h : ℚ := 5/16
def v : ℚ := 3/1024
def c : ℚ := 4/5
def x : Atom := ⟨1,by decide,1,v⟩

theorem radius : Birth.Records.radius (Ival.point 0) ω = 13/16 := by
  unfold Birth.Records.radius
  norm_num [Ival.point,Ival.sites,Ival.hi,ω,field,transverse,bond]


theorem bare : bareEnergy ω 0 (L := 1) = energies h := by
  funext s
  simp [bareEnergy,energies,sign,spinSign,ω,field,bond,h]

theorem prefix_filter : χ.fδ (cutoff num ω 0 (Ival.point 0)) (2*h) = c := by
  have e : cutoff num ω 0 (Ival.point 0) = 13/32 := by
    change Birth.Records.radius (Ival.point 0) ω * num.ε ^ num.κpre = _
    rw [radius,Birth.Construction.prefixFactor]; norm_num
  rw [e]
  norm_num [Cutoff.fδ,χ,h,c,Real.smoothTransition.one_of_one_le,Real.smoothTransition.zero_of_nonpos]

def init : Snap := ⟨[],[x],[]⟩
def qpre (j : ℕ) := tick 3 j (fun d => decide (d=j)) (fun a => genQ a.degree c a) (rawQ h c) true
def q : ℕ → Snap
  | 0 => init
  | k+1 => qpre (k+1) (q k)

abbrev pre (k : ℕ) := Prefix.run χ num 3 (hardMask num.τ0 ω) γ ω 0 1 k
abbrev preP (k : ℕ) := packets χ num 3 (hardMask num.τ0 ω) γ ω 0 1 k

theorem leaf_eq : leaf γ ω 0 (0 : Fin 1) = encode false x := by
  have f : (Pi.single (0 : Fin 1) (1 : Fin 2)) = fun _ => (1 : Fin 2) := by
    funext i
    have : i = 0 := Subsingleton.elim ..; subst i; simp
  simp [leaf,encode,x,v,γ,ω,transverse,f]
  funext s
  norm_num [row]

theorem prefix_matches (k : ℕ) : (q k).matches (pre k) (preP k) := by
  induction k with
  | zero =>
    have m : hardMask num.τ0 ω 0 = true := by norm_num [hardMask,num,Birth.Construction.num,ω,transverse]
    have l : leaves γ ω 0 1 = [encode false x] := by
      rw [leaves,List.ofFn_succ]; exact congrArg (fun y => [y]) leaf_eq
    simp only [pre,preP,q,init,Snap.matches,packets,Prefix.run,initial,l]
    simp [encode,Ival.point,m]
  | succ k ih =>
    exact step_matches (q k) (pre k) (preP k) ih (k+1) (fun d => decide (d=k+1))
      (invert χ num ω 0) (Prefix.residual χ num ω 0)
      (fun a => genQ a.degree c a) (rawQ h c) true
      (fun x _ => prefix_inverse_model _ _ _ _ _ _ bare prefix_filter x)
      (fun x _ => prefix_raw_model _ _ _ _ _ _ bare prefix_filter x)

def e : ℚ := h + c*v^2
def inv3 : ℚ := 1/(2*e)
def win (d : ℕ) := decide (3 ≤ d ∧ d < 4)
def W := (q 2).V.filter fun a => win a.degree
def O := W.map offQ
def G := O.map (genQ 2 inv3)
def finalQ := tick 3 3 win (genQ 2 inv3) (rawQ e inv3) false (q 2)

theorem energy_at_three : energy ω 0 (pre 2).diagonal = energies e := by
  funext s
  rw [energy,(prefix_matches 2).1,bare,total_entry]
  have d (i : Fin 2) : ((q 2).D.map (fun a => entryQ a i i)).sum =
      (if i = 0 then c*v^2 else -(c*v^2)) := by fin_cases i <;> decide +kernel
  rw [d,Complex.ratCast_re]
  by_cases hi : s 0 = 0 <;> simp [energies,sign,hi,e]
  ring

theorem regular_filter : χ.fδ (δ num ω 0 3) (2*e) = inv3 := by
  have dr : δ num ω 0 3 = 13/128 := by
    rw [δ,radius]
    have eq : num.ε ^ (num.κ * (3:ℕ)) = (num.ε ^ num.κpre)^3 := by
      exact Real.rpow_mul_natCast (by norm_num [num,Birth.Construction.num]) _ _
    rw [eq,Birth.Construction.prefixFactor]; norm_num
  rw [Cutoff.fδ,dr,χ.one]
  · norm_num [inv3,e,c,h,v]
  · norm_num [e,c,h,v]

theorem off_grade (a : Atom) (hm : a ∈ O) : a.degree = 3 := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
  have hn := (List.mem_filter.mp hz).2
  simp [win] at hn
  change z.degree = 3
  omega

theorem gen_match (a : Atom) (hm : a ∈ O) :
    generator χ num ω 0 (9/10) 3 (pre 2) (encode false a) = encode true (genQ 2 inv3 a) := by
  have p : ⌊(9/10 : ℝ)*3⌋₊ = 2 := by norm_num
  unfold generator
  rw [show (encode false a).degree = 3 from off_grade a hm,energy_at_three]
  simpa only [Nat.cast_ofNat,p] using encode_inverse χ _ e inv3 2 regular_filter a

theorem raw_match (a : Atom) (hm : a ∈ O) :
    newRaw χ num ω 0 (pre 2) (encode false a) = encode false (rawQ e inv3 a) := by
  unfold newRaw
  rw [show (encode false a).degree = 3 from off_grade a hm,energy_at_three]
  exact encode_raw χ _ e inv3 regular_filter a

abbrev test := trial χ num ω 0 γ (9/10) 3 3 4

theorem final_matches : finalQ.matches test.state test.origins :=
  step_matches (q 2) (pre 2) (preP 2) (prefix_matches 2) 3 win
    (generator χ num ω 0 (9/10) 3 (pre 2)) (newRaw χ num ω 0 (pre 2))
    (genQ 2 inv3) (rawQ e inv3) false gen_match raw_match

end ImbrieModel.RegularRun.Spin.Sample
