import imbrie.ext.bounded_mbl.PhysicalRatioLookahead
import imbrie.ext.bounded_mbl.SweepHistory
import imbrie.ext.bounded_mbl.SecondIslands

/-! # Joint costs of clear failures of the second physical ratio test -/

open MBL MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace BoundedMBL.PhysicalRatioLookahead
open Multiscale
variable {L : ℕ}

/-- The physical rotated matrices and the clear-site tests can share fields.
Their bare dominating events need only disjoint flip balls. -/
theorem disjoint_ball_failure_law :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ}, 0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ)
      {ι : Type} (T : Finset ι) (c : ι → Fin L) (r : ι → ℕ),
      (∀ i∈T, ∀ j∈T, i≠j → Disjoint (ball (c i) (r i)) (ball (c j) (r j))) →
      ∀ (P : Set Disorder), MeasurableSet P →
      (∀ j∈T, ∀ i∈ball (c j) (r j), ∀ ω z, Function.update ω i.val z ∈ P ↔ ω∈P) →
      law (P ∩ {ω | ∀ j∈T, ω∈ballFailure J Δ x (c j) (r j)}) ≤
        law P*∏ j∈T, ballCharge x (c j) (r j) := by
  classical
  obtain ⟨δ,hd,run⟩ := ball_failure_envelope
  refine ⟨δ,hd,?_⟩
  intro J x hx sm hop Δ L ι T c r dis P mp fresh
  choose B sub mb localB bill using fun j => run hx sm hop Δ L (c j) (r j)
  let prior (S : Finset ι) := P ∩ {ω | ∀ j∈S,ω∈B j}
  have meas (S : Finset ι) : MeasurableSet (prior S) := by
    apply mp.inter
    simp only [Set.ofPred_forall]
    exact MeasurableSet.biInter (Finset.countable_toSet S) fun j _ => mb j
  apply (measure_mono (t:=prior T) (fun ω hw => ⟨hw.1,fun j hj => sub j (hw.2 j hj)⟩)).trans
  have inductionBound (S : Finset ι) (hST : S⊆T) : law (prior S)≤law P*∏ j∈S, ballCharge x (c j) (r j) := by
    induction S using Finset.induction_on with
    | empty => simp [prior]
    | @insert a S ha ih =>
      have aT := hST (Finset.mem_insert_self a S)
      have sT : S⊆T := (Finset.subset_insert a S).trans hST
      have stable (i) (hi : i∈ball (c a) (r a)) (ω : Disorder) (z : ℝ) :
          Function.update ω i.val z∈prior S ↔ ω∈prior S := by
        have eq (j) (hj : j∈S) := localB j (Function.update ω i.val z) ω
        have fix (j) (hj : j∈S) : Function.update ω i.val z∈B j ↔ ω∈B j := by
          apply eq j hj
          intro u hu
          have ne : u≠i := by
            intro same; subst u
            exact Finset.disjoint_left.mp (dis a aT j (sT hj) (fun e => ha (e ▸ hj))) hi hu
          exact Function.update_of_ne (fun h => ne (Fin.ext h)) _ _
        change (_ ∧ ∀ j∈S, _) ↔ (_ ∧ ∀ j∈S, _)
        exact and_congr (fresh a aT i hi ω z) (forall_congr' fun j => forall_congr' (fix j))
      have inc : prior (insert a S) ⊆ prior S ∩ B a := by
        intro ω h
        exact ⟨⟨h.1,fun j hj => h.2 j (Finset.mem_insert_of_mem hj)⟩,h.2 a (Finset.mem_insert_self ..)⟩
      refine (measure_mono inc).trans ((bill a (meas S) stable).trans ?_)
      rw [Finset.prod_insert ha]
      exact (mul_le_mul_left (ih sT) (ballCharge x (c a) (r a))).trans_eq (by ac_rfl)
  exact inductionBound T le_rfl

/-- For equal radii a largest residue class modulo 2r+1 has disjoint flip
balls. A per-ball price q^(2r+1) pays for every prescribed center. -/
theorem packed_ball_failure_law :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ}, 0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L r : ℕ)
      (S : Finset (Fin L)) {q : ℝ≥0∞}, q≤1 →
      (∀ c∈S, ballCharge x c r≤q^(2*r+1)) →
      law {ω | ∀ c∈S, ω∈ballFailure J Δ x c r}≤q^S.card := by
  classical
  obtain ⟨δ,hd,run⟩ := disjoint_ball_failure_law
  refine ⟨δ,hd,?_⟩
  intro J x hx sm hop Δ L r S q hq rate
  obtain ⟨F,hFS,hcard,hcolor⟩ := largest_color (2*r+1) (by omega) (S.map Fin.valEmbedding)
  have existsC (j : F) := Finset.mem_map.mp (hFS j.property)
  let c (j : F) : Fin L := (existsC j).choose
  have inside (j : F) : c j∈S := (existsC j).choose_spec.1
  have eq (j : F) : (c j).val=j.val := (existsC j).choose_spec.2
  have dis (i : F) (_ : i∈(Finset.univ : Finset F)) (j : F) (_ : j∈(Finset.univ : Finset F))
      (ne : i≠j) : Disjoint (ball (c i) r) (ball (c j) r) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hi hj
    have mod : i.val ≡ j.val [MOD 2*r+1] := hcolor _ i.property _ j.property
    have diff : i.val≠j.val := fun e => ne (Subtype.ext e)
    simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,eq] at hi hj
    rcases lt_or_gt_of_ne diff with lt | gt
    · have := Nat.le_of_dvd (by omega : 0 < j.val-i.val) mod.dvd'; omega
    · have := Nat.le_of_dvd (by omega : 0 < i.val-j.val) mod.symm.dvd'; omega
  have joint := run hx sm hop Δ L Finset.univ c (fun _ => r) dis Set.univ MeasurableSet.univ (by simp)
  simp only [Set.univ_inter,measure_univ,one_mul] at joint
  apply (measure_mono (s:={ω | ∀ c∈S, ω∈ballFailure J Δ x c r}) (t:={ω | ∀ i∈(Finset.univ : Finset F), ω∈ballFailure J Δ x (c i) r})
    (fun _ h i _ => h _ (inside i))).trans (joint.trans _)
  calc
    _ ≤ ∏ _ : F, q^(2*r+1) := Finset.prod_le_prod fun i _ => rate _ (inside i)
    _ = q^((2*r+1)*F.card) := by simp [pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one (bot_le : 0≤q) hq (by simpa using hcard)


/-- Mark exactly the centers for which some clear transition fails the actual
post-sweep ratio test. -/
def failureCenters (J Δ x : ℝ) (L r : ℕ) (ω : Disorder) : Region L :=
  Finset.univ.filter (fun c => ω∈ballFailure J Δ x c r)

theorem uniform_charge (r : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {x : ℝ}, 0≤x → x≤1 → ∀ {L} (c : Fin L), ballCharge x c r≤ENNReal.ofReal (C*x) := by
  let m := |massConstant|+1
  let n := 2*(r+4)+1+(2*r+1)
  let C := (2:ℝ)^n*(m+2*((2*r+1:ℕ):ℝ)*m)
  have mp : 0 < m := by dsimp [m]; positivity
  have price : massConstant ≤ m := (le_abs_self _).trans (by dsimp [m]; linarith)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro x hx small L c
  have f := MFI.card_ball_le c r
  have w := MFI.card_ball_le c (r+4)
  have fc : ((ball c r).card:ℝ)≤((2*r+1:ℕ):ℝ) := by exact_mod_cast f
  have cube : x^3≤x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr small),mul_nonneg (sq_nonneg x) (sub_nonneg.mpr small)]
  have cost : massConstant*x^3 ≤ m*x := (mul_le_mul_of_nonneg_right price (by positivity)).trans
    (mul_le_mul_of_nonneg_left cube mp.le)
  have correction := (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg (ball c r).card)).trans (mul_le_mul_of_nonneg_right fc (mul_nonneg mp.le hx))
  unfold ballCharge
  rw [← ENNReal.ofReal_ofNat (n:=2),← ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have power := pow_le_pow_right₀ (by norm_num : 1≤(2:ℝ)) (add_le_add w f)
  calc
    _ ≤ (2:ℝ)^((ball c (r+4)).card+(ball c r).card)*((m+2*((2*r+1:ℕ):ℝ)*m)*x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [correction,mul_le_mul_of_nonneg_right price hx,mul_nonneg mp.le hx,
        mul_nonneg (by positivity : 0≤((2*r+1:ℕ):ℝ)) (mul_nonneg mp.le hx)]
    _ ≤ _ := by dsimp only [C,n]; calc
      _ ≤ (2:ℝ)^(2*(r+4)+1+(2*r+1))*((m+2*((2*r+1:ℕ):ℝ)*m)*x) := mul_le_mul_of_nonneg_right power (by positivity)
      _ = _ := by ring

/-- For any chosen decay rate q>0 and fixed flip/guard radii, sufficiently
small hopping gives a volume-uniform exponential radius law for the guarded
partition of clear failed centers. -/
theorem guarded_failure_radius (r guard : ℕ) {q : ℝ} (hq : 0<q) (hq1 : q≤1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ {J x : ℝ}, 0<x → x≤δ → |J|=x^2 → ∀ (Δ : ℝ) (L : ℕ) (i : Fin L) (m : ℕ),
      law {ω | let c := guardPartition (failureCenters J Δ x L r ω) guard
               ¬HeavyTail.blockSites c (c.index i) ⊆ ball i ((2*guard+1)*m)} ≤
        2*((((2*guard+1:ℕ):ℝ≥0∞))*ENNReal.ofReal q)^m := by
  classical
  obtain ⟨d,hd,run⟩ := packed_ball_failure_law
  obtain ⟨C,hC,uniform⟩ := uniform_charge r
  refine ⟨min d (min 1 (q^(2*r+1)/C)),lt_min hd (lt_min zero_lt_one (by positivity)),?_⟩
  intro J x hx sm hop Δ L i m
  have x1 := sm.trans (min_le_right ..)
  have rate (c : Fin L) : ballCharge x c r≤(ENNReal.ofReal q)^(2*r+1) := by
    rw [← ENNReal.ofReal_pow hq.le]
    exact (uniform hx.le (x1.trans (min_le_left ..)) c).trans (ENNReal.ofReal_le_ofReal
      (by simpa [mul_comm] using (le_div_iff₀ hC).mp (x1.trans (min_le_right ..))))
  let bad (a : ℕ) := {ω | ∃ c : Fin L, c.val=a ∧ ω∈ballFailure J Δ x c r}
  apply law_block_radius_of_defects (show guard<2*guard+1 by omega) _ bad
  · intro S
    by_cases inside : ∀ j∈S, j<L
    · let site (j : S) : Fin L := ⟨j.val,inside j.val j.property⟩
      let T := Finset.univ.image site
      have inject : Function.Injective site := fun _ _ he => Subtype.ext (congrArg Fin.val he)
      have count : T.card=S.card := by simp [T,Finset.card_image_of_injective _ inject]
      have bound := run hx (sm.trans (min_le_left ..)) hop Δ L r T (q:=ENNReal.ofReal q)
        (by simpa using ENNReal.ofReal_le_ofReal hq1) (fun c _ => rate c)
      apply (measure_mono (t:={ω | ∀ c∈T, ω∈ballFailure J Δ x c r}) ?_).trans (count ▸ bound)
      intro ω hw c hc
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨z,eq,hit⟩ := hw j.val j.property
      exact (show z=site j from Fin.ext eq) ▸ hit
    · push Not at inside
      obtain ⟨j,hj,tooLarge⟩ := inside
      have empty : {ω | ∀ a∈S, ω∈bad a}=∅ := Set.eq_empty_iff_forall_notMem.mpr (by
        intro ω all
        obtain ⟨z,eq,_⟩ := all j hj
        omega)
      simp [empty]
  · intro ω p h he
    have fail : ¬guardCut (failureCenters J Δ x L r ω) guard (p+guard) :=
      fun cut => (guardPartition_cuts _ _ _ h).mpr cut he
    simp only [guardCut,not_forall,not_or,not_lt] at fail
    obtain ⟨c,hc,hl,hr⟩ := fail
    exact ⟨⟨c.val-p,by omega⟩,c,by dsimp; omega,(Finset.mem_filter.mp hc).2⟩

end BoundedMBL.PhysicalRatioLookahead
