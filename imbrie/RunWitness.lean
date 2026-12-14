import imbrie.RunSpinSample
import imbrie.RunSpinLabels
import imbrie.RunGrades

/-! A computed one-spin birth with two ordinary prefix steps and a nonzero regular rotation. -/
noncomputable section
open MBL Matrix
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.RegularRun.Spin.Sample
open Prefix
open Birth.Geometry (Ival)

private theorem offList :
    principals (pre 2) 3 4 = O.map (encode false) := by
  simp [principals,(prefix_matches 2).2.1,O,W,win,selected,List.filter_map,List.map_map,
    Function.comp_def,(encode_parts _).2]
  rfl

private theorem generators_eq :
    shellList χ num ω 0 (9/10) 3 4 (pre 2) = G.map (encode true) := by
  rw [shellList,offList]
  simp only [G,List.map_map,Function.comp_def]
  exact List.map_congr_left gen_match

theorem sample_shell_grades :
    (shellList χ num ω 0 (9/10) 3 4 (pre 2)).map Term.degree = [2,2,2,2] := by
  rw [generators_eq,List.map_map]
  change G.map Atom.degree = _
  decide +kernel

private theorem skewEntry (a : Atom) :
    (encode true a).value up down = (if a.flip = 0 then 0 else (a.coeff : ℂ)) := by
  have hs : down = up + (fun _ => a.flip) ↔ a.flip = 1 := by
    constructor
    · intro e
      simpa [up,down] using (congrFun e 0 : (1 : Fin 2) = 0+a.flip).symm
    · intro e; rw [e]; rfl
  change (if down = up + (fun _ => a.flip) then ((row true a up : ℝ) : ℂ) else 0) = _
  rw [if_congr hs rfl rfl]
  rcases a with ⟨d,hd,f,v⟩
  fin_cases f <;> simp [row,sign,up]

private def qSkew (as : List Atom) : ℚ := (as.map (fun a => if a.flip = 0 then 0 else a.coeff)).sum

private theorem skewSum (as : List Atom) :
    total (as.map (encode true)) up down = (qSkew as : ℂ) := by
  induction as with
  | nil => simp [qSkew]
  | cons x xs ih =>
    by_cases h : x.flip = 0 <;> simp [qSkew,skewEntry,h] at ih ⊢ <;> exact ih

theorem regular_entry :
    total (shellList χ num ω 0 (9/10) 3 4 (pre 2)) up down = -9/262149760 := by
  rw [generators_eq,skewSum,show qSkew G = -9/262149760 by decide +kernel]
  norm_num

private def flag (p : PView) : Bool := decide (p.born = 0 ∨ p.raw.value ≠ 0)
private theorem encoded_zero (a : Atom) : (encode false a).value = 0 ↔ a.coeff = 0 := by
  constructor
  · intro h
    have e := congrFun (congrFun h up) (fun _ => a.flip)
    simpa [encode_entry,entryQ,up] using e
  · intro h
    ext s t
    simp [encode_entry,entryQ,h]

theorem old_seed : test.oldSeed = true := by
  have eq := congrArg (fun ps : List PView => ps.any flag) (prefix_matches 2).2.2
  change (preP 2).any _ = true
  simp only [List.any_map,Function.comp_def] at eq
  change ((preP 2).any (fun p => flag (view p))) = true
  rw [eq]
  have testFlag (p : OriginQ) : flag (viewQ p) = decide (p.born = 0 ∨ p.raw.coeff ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [flag,viewQ,encoded_zero]
  simp_rw [testFlag]
  decide +kernel

theorem fresh_seed : test.freshSeed = false := by
  change (principals (pre 2) 3 4).any _ = false
  rw [offList,List.any_map]
  apply List.any_eq_false.mpr
  intro a ha
  change ¬ decide ((newRaw χ num ω 0 (pre 2) (encode false a)).value ≠ 0) = true
  simp only [raw_match a ha,encoded_zero,decide_eq_true_eq,not_not]
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
  by_cases hv : z.flip = 0 <;> norm_num [rawQ,offQ,scaleQ,hv,e,inv3,h,c,v]

/-- Rational entries of the low pending list, retaining all ordered occurrences in the replay. -/
private def lowQ (p : OriginQ) := p.listed.filter (fun a => decide (a.degree < 4))
private def kEntry (i j : Fin 2) : ℚ :=
  (if i = j then (if i = 0 then h else -h) else 0) +
  (finalQ.D.map (fun a => entryQ a i j)).sum +
  ((finalQ.P.flatMap lowQ).map (fun a => entryQ a i j)).sum

private theorem low_eq : test.origins.flatMap (low 4) =
    (finalQ.P.flatMap lowQ).map (encode false) := by
  let f (v : PView) := v.listed.filter fun a => decide (a.degree < 4)
  have eq := congrArg (fun ps : List PView => ps.flatMap f) final_matches.2.2
  simp only [List.flatMap_map] at eq
  rw [show test.origins.flatMap (low 4) = test.origins.flatMap (fun p => f (view p)) from rfl,eq]
  simp [f,viewQ,lowQ,List.filter_map,List.map_flatMap,Function.comp_def,encode]
  rfl

theorem block_entry (i j : Fin 2) :
    spinMatrix (test.block ω 0 4) i j = (kEntry i j : ℂ) := by
  change (test.block ω 0 4) (fun _ => i) (fun _ => j) = _
  unfold Trial.block absorbed
  simp only [Matrix.add_apply,final_matches.1,low_eq,total_entry]
  have eq : (fun _ : Fin 1 => i) = (fun _ => j) ↔ i = j :=
    ⟨fun h => congrFun h 0,fun h => congrArg (fun a _ => a) h⟩
  simp only [bareDiagonal,diagonal_apply,bare,energies,sign,kEntry,eq]
  split_ifs <;> push_cast <;> ring

def zB : ℚ := 67112550427/214753083392
def xB : ℚ := 2457591/1677721600

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem block_values (i j : Fin 2) :
    kEntry i j = (if i = j then (if i = 0 then zB else -zB) else xB) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem birth_matrix (i j : Fin 2) : spinMatrix (test.block ω 0 4) i j =
    ((if i = j then (if i = 0 then zB else -zB) else xB : ℚ) : ℂ) := by
  rw [block_entry,block_values]

theorem block_offDiagonal : (test.block ω 0 4) up down = (xB : ℂ) := by
  change spinMatrix (test.block ω 0 4) 0 1 = _
  rw [block_entry,block_values]; norm_num

private theorem gap_lower (M : Op 1) :
    |((spinMatrix M 0 0)-(spinMatrix M 1 1)).re| ≤ gap₂ M := by
  unfold gap₂
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith [Complex.normSq_nonneg (spinMatrix M 0 1)]

theorem original_test : test.originalEvent = false := by
  have factor : num.ε ^ (num.κB * (3 : ℕ)) = (1/8 : ℝ) := by
    rw [Real.rpow_mul_natCast (by norm_num [num,Birth.Construction.num])]
    change (num.ε ^ num.κpre)^3 = _
    rw [Birth.Construction.prefixFactor]; norm_num
  have lo := gap_lower (boxHam γ ω 0 1)
  have table (i : Fin 2) : spinMatrix (boxHam γ ω 0 1) i i = (energies h (fun _ => i) : ℂ) := by
    change (boxHam γ ω 0 1) (fun _ => i) (fun _ => i) = _
    fin_cases i <;> norm_num [boxHam,bareDiagonal,bare,flipTerm,siteOp,pauli]
  rw [table,table] at lo
  norm_num [energies,sign,h] at lo
  change decide (gap₂ _ < (Real.sqrt (3*(3:ℕ))+1)* (num.ε ^ (num.κB * (3:ℕ)))) = false
  rw [factor]
  norm_num
  linarith

theorem sample_threshold : test.birthThreshold = 13/128 := by
  have factor : num.ε ^ (num.κB * (3 : ℕ)) = (1/8 : ℝ) := by
    rw [Real.rpow_mul_natCast (by norm_num [num,Birth.Construction.num])]
    change (num.ε ^ num.κpre)^3 = _
    rw [Birth.Construction.prefixFactor]; norm_num
  change Birth.Records.radius (Ival.point 0) ω * _ = _
  rw [radius,factor]; norm_num

theorem sample_gap : 13/128 ≤ gap₂ (test.block ω 0 4) := by
  have lo := gap_lower (test.block ω 0 4)
  rw [block_entry,block_entry,block_values,block_values] at lo
  norm_num [zB] at lo
  linarith

theorem decision_born : test.decision ω 0 4 = .born := by
  simp [Trial.decision,old_seed,fresh_seed,original_test,sample_threshold,not_lt.mpr sample_gap]

theorem sample_labels :
    (RegularRun.run χ num ω 0 γ (9/10) 3 3 4).labels =
      some ⟨1,lowerProjector (test.block ω 0 4),upperProjector (test.block ω 0 4)⟩ :=
  labels_at_birth test _ _ _ decision_born (by rw [sample_threshold]; norm_num)

theorem one_spin_run :
    let s := RegularRun.run χ num ω 0 γ (9/10) 3 3 4
    s.ref = .strong (test.block ω 0 4) ∧ s.pending = [] ∧
    (s.U : Op 1)*boxHam γ ω 0 1*star (s.U : Op 1) = s.ref.value ω 0 + s.regular.value ∧
    (test.block ω 0 4) up down ≠ 0 ∧
    total (shellList χ num ω 0 (9/10) 3 4 (pre 2)) up down ≠ 0 := by
  intro s
  have eq := RegularRun.run_exact χ num ω 0 γ (9/10) 3 3 4
  change _ = s.ref.value ω 0 + s.regular.value + pendingTotal (s.pending.map Packet.forget) at eq
  have out : s.ref = .strong (test.block ω 0 4) ∧ s.pending = [] := by
    change (finish ω 0 4 test).ref = _ ∧ (finish ω 0 4 test).pending = _
    simp only [finish,decision_born,ite_true,and_self]
  refine ⟨out.1,out.2,?_,?_,?_⟩
  · rw [out.2] at eq
    simpa only [List.map_nil,pendingTotal,List.sum_nil,add_zero] using eq
  · rw [block_offDiagonal]; norm_num [xB]
  · rw [regular_entry]; norm_num

theorem sample_history :
    history χ num ω 0 γ (9/10) 3 3 4 =
      ⟨true,[⟨3,Ival.point 0,Ival.point 0,Ival.point 0⟩]⟩ := by
  have hard : Birth.Stage.hardMask num.τ0 ω 0 = true := by
    norm_num [Birth.Stage.hardMask,num,Birth.Construction.num,ω,transverse]
  simp only [history,hard,decision_born,↓reduceIte]

theorem sample_floor :
    let v := (RegularRun.run χ num ω 0 γ (9/10) 3 3 4).regular
    (∀ x ∈ v.listed, 4 ≤ x.degree) ∧ ∀ x, v.tail.Occurs x → 4 ≤ x.degree :=
  output_floor _ _ _ _ _ _ _ _ _ (by norm_num)

end ImbrieModel.RegularRun.Spin.Sample
