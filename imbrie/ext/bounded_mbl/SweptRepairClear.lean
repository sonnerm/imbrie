import imbrie.ext.bounded_mbl.SweptRepairLocalWidth
import imbrie.ext.bounded_mbl.MergedCoreRepairCutoff
import imbrie.ext.bounded_mbl.PhysicalRatioPacking

/-! # All spectator labels in an actually clear repaired flip ball -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal Classical
noncomputable section
namespace BoundedMBL.SweptRepairClear
open Multiscale Interaction LocalChargeRepair RepairedBlockSpectrum SweptLocalRepairWindows
variable {L : ℕ}

/-- Excluding marks out to distance two beyond the flip ball isolates each
of its spins on both sides. -/
theorem singleton_of_clear_two (A : Region L) (c : Composition L) (hc : FrozenCuts A c) (a : Fin L)
    (r : ℕ) (clear : Disjoint A (ball a (r+2))) {i : Fin L} (hi : i∈ball a r) {j : Fin L}
    (same : c.index j=c.index i) : j=i := by
  have cut (p : ℕ) (near : p=i.val ∨ p+1=i.val) (hp : p+1<L) :
      c.index ⟨p,by omega⟩ ≠ c.index ⟨p+1,hp⟩ := by
    apply (hc p hp).mpr
    intro k hk _
    by_contra! no
    apply Finset.disjoint_left.mp clear hk
    simp [ball] at hi ⊢; omega
  rcases lt_trichotomy j.val i.val with lt|eq|gt
  · have sep := agree_at_boundary c j i same (i.val-1) (by omega) (cut _ (Or.inr (by omega)) (by omega))
    have := sep.mp (by omega)
    omega
  · exact Fin.ext eq
  · have sep := agree_at_boundary c j i same i.val (by omega) (cut _ (Or.inl rfl) (by omega))
    have := sep.mpr le_rfl
    omega

theorem singleton_of_clear (A : Region L) (c : Composition L) (hc : FrozenCuts A c) (a : Fin L)
    (r : ℕ) (clear : Disjoint A (ball a (r+4))) {i : Fin L} (hi : i∈ball a r) {j : Fin L}
    (same : c.index j=c.index i) : j=i :=
  singleton_of_clear_two A c hc a r (clear.mono_right (by intro k hk; simp [ball] at hk ⊢; omega)) hi same

theorem guard_one (A : Region L) (c : Composition L) (hc : FrozenCuts A c) (a : Fin L) (r : ℕ)
    (clear : Disjoint A (ball a (r+4))) {i : Fin L} (hi : i∈ball a r) : c.blocksFun (c.index i)=1 := by
  have eq : HeavyTail.blockSites c (c.index i)={i} := by
    ext j
    simp only [HeavyTail.blockSites,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨fun h => singleton_of_clear A c hc a r clear hi h,fun h => h ▸ rfl⟩
  rw [← block_site_count,eq,Finset.card_singleton]

private theorem frozen_diagonal (S : Frame L) (F : Region L) (fl : FlipsIn F S.val)
    (D : Interaction L (Fin L)) (realD : D.RealDiagonal) (k : Fin L)
    (dis : Disjoint (D.region k) F) : inEigenbasis S (D.term k)=D.term k := by
  have comm : Commute S.val (D.term k) := by
    ext s t
    rw [realD k,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases ag : ∀ j∉F,s j=t j
    · rw [D.diagonal_entry_congr k s t (fun j hj => ag j (Finset.disjoint_left.mp dis hj)),mul_comm]
    · push Not at ag
      rw [fl s t ag,zero_mul,mul_zero]
  rw [inEigenbasis,comm.eq,Matrix.mul_assoc,show S.val*star S.val=1 from Unitary.coe_mul_star_self S,mul_one]

/-- On the cleared ball the actual diagonal of the repaired partial Hamiltonian
has exactly the bare energy differences, for every common exterior occupation. -/
theorem clear_gap (A : Region L) (c : Composition L) (hc : FrozenCuts A c) (J Δ : ℝ)
    (ω : Disorder) (a : Fin L) (r : ℕ) (clear : Disjoint A (ball a (r+4))) (s t : Config L)
    (ag : ∀ i∉ball a r,s i=t i) :
    let G := partialFrameEnergy A J Δ (frame A c hc J Δ) (fun j => ω j.val)
    G s-G t=bareEnergy Δ ω 0 L s-bareEnergy Δ ω 0 L t := by
  let D := Interaction.physical 0 Δ ω 0 L
  let K := failedSource J A
  let H := D.append K
  let F := ball a r
  let S := frame A c hc J Δ (fun j => ω j.val)
  obtain ⟨_,keep,fl,_⟩ := frame_spec A c hc J Δ (fun j => ω j.val)
  let rot (X : Interaction L (Fin L)) := {
    region := fun k => islandClosure c (X.region k), term := fun k => inEigenbasis S (X.term k),
    supported := fun k => keep _ (closure_closed c (X.region k)) _ ((X.supported k).mono fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,rfl⟩) : Interaction L (Fin L) }
  have totalRot (X : Interaction L (Fin L)) : (rot X).total=inEigenbasis S X.total := by
    simp [rot,total,inEigenbasis,Finset.sum_mul,Finset.mul_sum]
  have remote (X : Interaction L (Fin L)) (k : Fin L) (dis : Disjoint (X.region k) F) :
      (((rot X).term k) s s).re=(((rot X).term k) t t).re := by
    apply (rot X).diagonal_entry_congr
    intro i hi
    apply ag i
    intro inF
    obtain ⟨j,hj,same⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.disjoint_left.mp dis hj (singleton_of_clear A c hc a r clear inF same ▸ inF)
  have energyD : (rot D).energy s-(rot D).energy t=D.energy s-D.energy t := by
    simp only [Interaction.energy,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases dis : Disjoint (D.region k) F
    · rw [remote D k dis,D.diagonal_entry_congr k s t (fun j hj => ag j (Finset.disjoint_left.mp dis hj))]
      simp
    · obtain ⟨i,ik,iF⟩ := Finset.not_disjoint_iff.mp dis
      have frozen : Disjoint (D.region k) (mobileSites A) := by
        apply Finset.disjoint_left.mpr
        intro j jk jm
        obtain ⟨h,ha,_,edge⟩ := (Finset.mem_filter.mp jm).2
        apply Finset.disjoint_left.mp clear ha
        change j∈ball k 1 at jk
        change i∈ball k 1 at ik
        change i∈ball a r at iF
        simp [ball] at jk ik iF ⊢
        rcases edge with rfl|adj <;> omega
      change ((inEigenbasis S (D.term k)) s s).re-((inEigenbasis S (D.term k)) t t).re=_
      rw [frozen_diagonal S _ fl D (bare_real_diagonal Δ ω 0 L) k frozen]
  have energyK : (rot K).energy s=(rot K).energy t := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases on : k∈A
    · apply remote K k
      apply Finset.disjoint_left.mpr
      intro j jk jf
      apply Finset.disjoint_left.mp clear on
      change j∈ball k 1 at jk
      change j∈ball a r at jf
      simp [ball] at jk jf ⊢; omega
    · change ((inEigenbasis S (K.term k)) s s).re=((inEigenbasis S (K.term k)) t t).re
      simp [K,failedSource,select,on,inEigenbasis]
  have projected : partialHam J Δ (fields (fun j : Fin L => ω j.val)) 0 A=D.total+K.total := by
    simp [partialHam,D,K,failedSource,select,hopping,total,physical,boxHam,chainHam,fields,cutBond]
  have val (X : Interaction L (Fin L)) (u : Config L) : (X.total u u).re=X.energy u := by
    simp [total,Interaction.energy,Matrix.sum_apply]
  intro G
  have es (u : Config L) : G u=(rot D).energy u+(rot K).energy u := by
    change (inEigenbasis S (partialHam J Δ (fields (fun j : Fin L => ω j.val)) 0 A) u u).re=_
    rw [projected,show inEigenbasis S (D.total+K.total)=inEigenbasis S D.total+inEigenbasis S K.total by
      simp [inEigenbasis,mul_add,add_mul],← totalRot,← totalRot,Matrix.add_apply,Complex.add_re,val,val]
  have bare (u : Config L) : bareEnergy Δ ω 0 L u=D.energy u := val D u
  rw [es,es,bare,bare,energyK,add_sub_add_right_eq_sub,energyD]

/-- The bare gap uses only spin labels within one bond of the flip ball. -/
theorem bare_nearest (Δ : ℝ) (ω : Disorder) (a : Fin L) (r : ℕ) :
    LocalEnergyDifferences (bareEnergy Δ ω 0 L) (ball a r) (ball a (r+1)) := by
  let D := Interaction.physical 0 Δ ω 0 L
  let T (j : Fin L) : Region L := if hj : j.val+1<L then {j,⟨j.val+1,hj⟩} else {j}
  apply local_differences_of_sum _ (fun j s => (D.term j s s).re) T _ _ _ _ _
  · intro s
    change (D.total s s).re=_
    simp [total,Matrix.sum_apply]
  · intro j s t same
    have hj : j∈T j := by dsimp [T]; split_ifs <;> simp
    by_cases has : j.val+1<L
    · have hk : (⟨j.val+1,has⟩ : Fin L)∈T j := by simp [T,has]
      simp [D,physical,cutBond,has,zz,Anderson.siteOp_pauli_two,Matrix.diagonal_mul_diagonal,same _ hj,same _ hk]
    · simp [D,physical,cutBond,has,Anderson.siteOp_pauli_two,same _ hj]
  · intro j hit k hk
    obtain ⟨i,hi,near⟩ := Finset.not_disjoint_iff.mp hit
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and] at near ⊢
    by_cases live : j.val+1<L
    · simp [T,live] at hi hk
      rcases hi with rfl|rfl <;> rcases hk with rfl|rfl <;> (try dsimp at *) <;> omega
    · simp [T,live] at hi hk
      subst i; subst k; omega

/-- Tested matrix after selecting the whole old failed-bond mask. -/
def actual (J Δ x : ℝ) (ω : Disorder) : Op L :=
  let A := failedMask J Δ x L ω
  repaired A (islandPartition A) (islandPartition_cuts A) J Δ x ω

def ballFailure (J Δ x : ℝ) (a : Fin L) (r : ℕ) : Set Disorder :=
  {ω | ∃ s t : Config L, (∀ j∉ball a r,s j=t j) ∧ s≠t ∧
    x^2*|((actual J Δ x ω) s s).re-((actual J Δ x ω) t t).re|<‖(actual J Δ x ω) s t‖}

def clearCharge (x : ℝ) (a : Fin L) (r : ℕ) : ℝ≥0∞ :=
  (2:ℝ≥0∞)^((ball a (r+1)).card+(ball a r).card) *
    ENNReal.ofReal ((PhysicalRatioLookahead.massConstant*x+
      2*((ball a r).card*(PhysicalRatioLookahead.massConstant*x^3)))/2)

/-- All true ratio failures with arbitrary common spectator labels and an empty
four-site collar have one measurable envelope which reads only the fields in
the flip ball. -/
theorem sharp_clear_failure_envelope :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ) (a : Fin L) (r : ℕ),
      ∃ E : Set Disorder, {ω | Disjoint (failedMask J Δ x L ω) (ball a (r+4))} ∩ ballFailure J Δ x a r ⊆ E ∧
        MeasurableSet E ∧ (∀ ω ν : Disorder, (∀ j∈ball a r,ω j.val=ν j.val) → (ω∈E ↔ ν∈E)) ∧
        ∀ {P : Set Disorder}, MeasurableSet P →
          (∀ i∈ball a r,∀ ω z,Function.update ω i.val z∈P ↔ ω∈P) →
          law (P∩E) ≤ law P*clearCharge x a r := by
  obtain ⟨δ,hδ,run⟩ := actual_ratio_local_width
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L a r
  let F := ball a r
  let W := ball a (r+1)
  let b := PhysicalRatioLookahead.massConstant*x^3
  let ε := PhysicalRatioLookahead.massConstant*x+2*(F.card*b)
  have bp : 0≤b := mul_nonneg PhysicalRatioLookahead.massConstant_pos.le (pow_nonneg hx.le _)
  have sub : F ⊆ W := by intro j hj; simp [F,W,ball] at hj ⊢; omega
  obtain ⟨E,incl,me,loc,bill⟩ := PhysicalRatioLookahead.bare_menu_envelope Δ ε F W sub
    (fun ω => bare_nearest Δ ω a r)
  refine ⟨E,?_,me,loc,bill⟩
  · rintro ω ⟨clear,s,t,agree,ne,bad⟩
    let A := failedMask J Δ x L ω
    let c := islandPartition A
    have cover : FreeRotation.changedSites s t⊆F := by
      intro j hj
      by_contra absent
      exact (Finset.mem_filter.mp hj).2 (agree j absent)
    have len (j) (hj : j∈FreeRotation.changedSites s t) : c.blocksFun (c.index j) ≤ 1 :=
      (guard_one A c (islandPartition_cuts A) a r clear (cover hj)).le
    let Y := repaired A c (islandPartition_cuts A) J Δ x ω
    change x^2*|(Y s s).re-(Y t t).re|<‖Y s t‖ at bad
    have gap := run hx sm hop Δ L A c (islandPartition_cuts A) ω rfl s t ne 1 len (sq_pos_of_pos hx) (z:=0)
      (by rw [sub_zero]; exact bad)
    simp only [sub_zero,Nat.cast_one,one_mul,clear_gap A c (islandPartition_cuts A) J Δ ω a r clear s t agree] at gap
    obtain ⟨i,flip⟩ := Function.ne_iff.mp ne
    have inF : i∈F := by by_contra h; exact flip (agree i h)
    apply incl
    refine ⟨s,t,agree,⟨i,inF,flip⟩,gap.trans ?_⟩
    have count : ((FreeRotation.changedSites s t).card:ℝ)≤F.card := by exact_mod_cast Finset.card_le_card cover
    have e0 : b*(x^2)⁻¹=PhysicalRatioLookahead.massConstant*x := by dsimp [b]; field_simp
    dsimp only [ε]
    rw [← e0]
    change b*((x^2)⁻¹+2*_)≤_
    nlinarith only [mul_le_mul_of_nonneg_right count bp]

theorem clear_failure_envelope :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ) (a : Fin L) (r : ℕ),
      ∃ E : Set Disorder, {ω | Disjoint (failedMask J Δ x L ω) (ball a (r+4))} ∩ ballFailure J Δ x a r ⊆ E ∧
        MeasurableSet E ∧ (∀ ω ν : Disorder, (∀ j∈ball a r,ω j.val=ν j.val) → (ω∈E ↔ ν∈E)) ∧
        ∀ {P : Set Disorder}, MeasurableSet P →
          (∀ i∈ball a r,∀ ω z,Function.update ω i.val z∈P ↔ ω∈P) →
          law (P∩E) ≤ law P*PhysicalRatioLookahead.ballCharge x a r := by
  obtain ⟨δ,hδ,run⟩ := sharp_clear_failure_envelope
  refine ⟨δ,hδ,?_⟩
  intro J x hx sm hop Δ L a r
  obtain ⟨E,sub,me,loc,bill⟩ := run hx sm hop Δ L a r
  refine ⟨E,sub,me,loc,?_⟩
  intro P mp fresh
  have subW : ball a (r+1)⊆ball a (r+4) := by intro j hj; simp [ball] at hj ⊢; omega
  have pow := pow_le_pow_right' (show (1:ℝ≥0∞)≤2 by norm_num) (Nat.add_le_add_right (Finset.card_le_card subW) (ball a r).card)
  exact (bill mp fresh).trans (mul_le_mul_right (mul_le_mul_left pow _) _)

/-- The existential event includes every common exterior label and every
actual first-sweep mask with the stated clear collar. -/
theorem clear_failure_rate (r : ℕ) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧ ∀ {J x : ℝ},0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ) (a : Fin L),
      law ({ω | Disjoint (failedMask J Δ x L ω) (ball a (r+4))} ∩ ballFailure J Δ x a r) ≤ ENNReal.ofReal (C*x) := by
  obtain ⟨δ,hδ,run⟩ := clear_failure_envelope
  obtain ⟨C,hC,rate⟩ := PhysicalRatioLookahead.uniform_charge r
  refine ⟨min δ 1,C,lt_min hδ zero_lt_one,hC,?_⟩
  intro J x hx sm hop Δ L a
  obtain ⟨E,sub,_,_,bill⟩ := run hx (sm.trans (min_le_left ..)) hop Δ L a r
  have lone : law E≤PhysicalRatioLookahead.ballCharge x a r := by
    simpa using bill (P:=Set.univ) MeasurableSet.univ (by simp)
  exact (measure_mono sub).trans (lone.trans (rate hx.le (sm.trans (min_le_right ..)) a))

end BoundedMBL.SweptRepairClear
