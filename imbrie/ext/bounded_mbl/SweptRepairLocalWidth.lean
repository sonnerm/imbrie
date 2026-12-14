import imbrie.ext.bounded_mbl.SweptLocalRepairWindows
import imbrie.ext.bounded_mbl.DressedIslandHulls

/-! # A repaired ratio pays only for blocks meeting its two labels' differences

Unbounded guarded components elsewhere in the sample do not enter the
deterministic error used to test a pair of repaired levels. -/

open MBL Matrix MBL.Imbrie MBL.LightCone MeasureTheory
open scoped Matrix.Norms.L2Operator Classical
noncomputable section
namespace BoundedMBL.SweptLocalRepairWindows
open Multiscale Interaction PhysicalRatioLookahead LocalChargeRepair RepairedBlockSpectrum
variable {L : ℕ} {κ : Type} [Fintype κ]

def transported {S : Frame L} (c : Composition L)
    (keep : ∀ Z,BlockClosed c Z → ∀ X,MFI.SupportedOn Z X → MFI.SupportedOn Z (inEigenbasis S X))
    (R : Interaction L κ) : Interaction L κ where
  region k := islandClosure c (R.region k)
  term k := inEigenbasis S (R.term k)
  supported k := keep _ (closure_closed c (R.region k)) _ ((R.supported k).mono fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,rfl⟩)

private theorem transported_touch {S : Frame L} (c : Composition L) (keep) (R : Interaction L κ)
    {b : ℝ} (mass : R.Bounded 0 b) (F : Region L) :
    let E := transported (S:=S) c keep R
    (∑ k, if Disjoint F (E.region k) then 0 else E.weight 0 k) ≤ (islandClosure c F).card*b := by
  intro E
  apply le_trans _ (touch_sum mass (islandClosure c F))
  apply Finset.sum_le_sum
  intro k _
  by_cases dis : Disjoint F (E.region k)
  · simp only [dis,ite_true]; split_ifs <;> first | rfl | exact R.weight_nonneg _ _
  obtain ⟨i,hi,inside⟩ := Finset.not_disjoint_iff.mp dis
  obtain ⟨j,hj,eq⟩ := (Finset.mem_filter.mp inside).2
  have live : ¬Disjoint (islandClosure c F) (R.region k) := Finset.not_disjoint_iff.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,eq.symm⟩,hj⟩
  rw [ite_eq_right dis,ite_eq_right live]
  simp [E,weight,transported,norm_inEigenbasis]

private theorem diag_drift (E : Interaction L κ) (F : Region L) {s t : Config L}
    (agree : ∀ i∉F,s i=t i) :
    |(E.total s s).re-(E.total t t).re| ≤ 2*∑ k, if Disjoint F (E.region k) then 0 else E.weight 0 k := by
  simp only [total,Matrix.sum_apply,Complex.re_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro k _
  by_cases dis : Disjoint F (E.region k)
  · have eq := E.diagonal_entry_congr k s t fun j hj => agree j (Finset.disjoint_left.mp dis.symm hj)
    simp [eq,dis]
  simp only [dis,ite_false,weight,zero_mul,Real.exp_zero,one_mul]
  have ent (u : Config L) := (Complex.abs_re_le_norm ((E.term k) u u)).trans (entry_le_norm (E.term k) u u)
  exact (abs_sub ..).trans ((add_le_add (ent s) (ent t)).trans_eq (by ring))

private theorem entry_touch (E : Interaction L κ) {s t : Config L} (i : Fin L) (flip : s i≠t i) :
    ‖E.total s t‖ ≤ ∑ k, if Disjoint {i} (E.region k) then 0 else E.weight 0 k := by
  rw [total,Matrix.sum_apply]
  apply (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
  intro k _
  by_cases hi : i∈E.region k
  · simpa [hi,weight] using entry_le_norm (E.term k) s t
  · have z := HeavyTail.apply_eq_zero_of_commute_z _ i ((E.supported k) i hi (pauli 2)).symm s t flip
    simp [hi,z]

private theorem closure_size (c : Composition L) (F : Region L) (m : ℕ)
    (len : ∀ i∈F,c.blocksFun (c.index i) ≤ m) : (islandClosure c F).card ≤ F.card*m := by
  have eq : islandClosure c F=F.biUnion fun i => HeavyTail.blockSites c (c.index i) := by
    ext i; simp [islandClosure,HeavyTail.blockSites,eq_comm]
  rw [eq]
  calc
    _ ≤ ∑ i∈F,(HeavyTail.blockSites c (c.index i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i∈F,m := Finset.sum_le_sum fun i hi => (block_site_count c _).le.trans (len i hi)
    _ = _ := by simp

/-- In the genuine repaired first-swept matrix the denominator drift uses only
the guarded blocks meeting a flipped spin. A large component disjoint from
the changed spins incurs no cost, regardless of its size. -/
theorem actual_ratio_local_width :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ)
      (A : Region L) (c : Composition L) (hc : FrozenCuts A c) (ω : Disorder),
      failedMask J Δ x L ω=A → ∀ s t : Config L,s≠t → ∀ m : ℕ,
      (∀ i∈FreeRotation.changedSites s t,c.blocksFun (c.index i) ≤ m) → ∀ {z q : ℝ},0<q →
      let Y := repaired A c hc J Δ x ω
      let G := partialFrameEnergy A J Δ (frame A c hc J Δ) (fun j => ω j.val)
      q*|(Y s s).re-(Y t t).re-z|<‖Y s t‖ → |G s-G t-z| ≤
        ((m:ℝ)* (massConstant*x^3))*(q⁻¹+2*(FreeRotation.changedSites s t).card) := by
  obtain ⟨δ,hδ,run⟩ := repaired_form
  obtain ⟨δ',hδ',bank⟩ := scaled_remainder
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  intro J x hx sm hop Δ L A c hc ω pattern s t ne m localSize z q hq Y G bad
  let S := frame A c hc J Δ (fun j => ω j.val)
  let D := inEigenbasis S (partialHam J Δ ω 0 A)
  let R := sweepTail (L:=L) J Δ x ω
  obtain ⟨K,split,diag,form,terms,_,_⟩ := run hx (sm.trans (min_le_left ..)) hop Δ L A c hc L c.blocksFun_le ω pattern
  have keep := (frame_spec A c hc J Δ (fun j => ω j.val)).2.1
  let E := transported (S:=S) c keep R
  have replace : K.total=E.total := Finset.sum_congr rfl fun k _ => (terms k).2
  have full : Y=D+E.total := split.trans (congrArg (_+·) replace)
  let F := FreeRotation.changedSites s t
  let b := massConstant*x^3
  have hp := massConstant_pos
  have bp : 0≤b := by dsimp [b]; positivity
  have mass : R.Bounded 0 b := ((bank hx (sm.trans (min_le_right ..)) hop Δ L ω).2.2).weaken (by norm_num)
  have agree (i) (hi : i∉F) : s i=t i := by simpa [F,FreeRotation.changedSites] using hi
  obtain ⟨i,flip⟩ := Function.ne_iff.mp ne
  have inF : i∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,flip⟩
  have single := closure_size c {i} m (fun j hj => (Finset.mem_singleton.mp hj) ▸ localSize i inF)
  have mono : ((islandClosure c {i}).card:ℝ) ≤ m := by exact_mod_cast (by simpa using single : _)
  have num : ‖Y s t‖ ≤ m*b := by
    rw [full,Matrix.add_apply,show D s t=0 from diag ne,zero_add]
    exact (entry_touch E i flip).trans ((transported_touch c keep R mass {i}).trans (mul_le_mul_of_nonneg_right mono bp))
  have paid : |(Y s s).re-(Y t t).re-z| ≤ m*b/q := (le_div_iff₀ hq).mpr (by nlinarith only [bad.le,num])
  have cost : ((islandClosure c F).card:ℝ) ≤ F.card*(m:ℝ) := by exact_mod_cast closure_size c F m localSize
  have touch := (transported_touch c keep R mass F).trans (mul_le_mul_of_nonneg_right cost bp)
  have drift := (diag_drift E F agree).trans (mul_le_mul_of_nonneg_left touch (by norm_num : (0:ℝ)≤2))
  have gap : G s-G t-z=((Y s s).re-(Y t t).re-z)-((E.total s s).re-(E.total t t).re) := by
    rw [full,show G s=(D s s).re from (form s).symm,show G t=(D t t).re from (form t).symm]
    simp only [Matrix.add_apply,Complex.add_re]; ring
  rw [gap]
  apply (abs_sub ..).trans ((add_le_add paid drift).trans_eq ?_)
  dsimp only [b,F]; ring

end BoundedMBL.SweptLocalRepairWindows
