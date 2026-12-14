import imbrie.ext.bounded_mbl.OrbitalRowLaw
import imbrie.ext.bounded_mbl.OrbitalSpectatorTail
import imbrie.ext.bounded_mbl.WindowBasis

/-! # Local representatives of all hopping entries flipping a marked orbital -/

open MBL Matrix Anderson MeasureTheory MBL.Imbrie MBL.LightCone BoundedRG.Jacobi
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation
variable {L n : ℕ}

private def leakRoot (J : ℝ) := Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)

private theorem cross_congr_off {F G : Fin L → Fin L → ℝ} (eq : ∀ x y,x≠y → F x y=G x y)
    (i : Fin L) (r : ℕ) : crossKernel F i r=crossKernel G i r := by
  unfold crossKernel
  congr 2 <;> apply Finset.sum_congr rfl <;> intro j _
  · split_ifs with h
    · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun x hx => eq x k ?_
      have a := Finset.mem_Iic.mp hk
      have b := Finset.mem_Ici.mp hx
      exact fun e => by subst k; omega
    · rfl
  · split_ifs with h
    · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun x hx => eq k x ?_
      have a := Finset.mem_Iic.mp hk
      have b := Finset.mem_Ici.mp hx
      exact fun e => by subst k; omega
    · rfl

private def crossError (J : ℝ) (i : Fin L) (r : ℕ) (ω : Disorder) :=
  crossKernel (fun x y => if x=y then 0 else amplitude J x y ω) i r

private theorem cross_meas (J : ℝ) (i : Fin L) (r : ℕ) : Measurable (crossError J i r) :=
  measurable_crossKernel _ (fun x y => by split <;> first | exact measurable_const | apply measurable_amplitude) i r

private theorem cross_int (J : ℝ) (i : Fin L) (r : ℕ) :
    Integrable (crossError J i r) law ∧ (∫ ω,crossError J i r ω ∂law)=
      crossKernel (fun x y : Fin L => ∫ ω,(if x=y then 0 else amplitude J x y ω) ∂law) i r := integral_crossKernel law
  (fun x y (ω : Disorder) => if x=y then 0 else amplitude J x y ω)
  (fun x y => by split <;> first | exact integrable_zero _ _ _ | apply integrable_amplitude) i r

private theorem cross_nn (J : ℝ) (i : Fin L) (r : ℕ) (ω : Disorder) : 0≤crossError J i r ω :=
  crossKernel_nonneg _ (fun x y => by split <;> first | exact le_rfl | exact abs_nonneg _) i r

private theorem mean_cross (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (i : Fin (n+1)) (r : ℕ) :
    (∫ ω,crossError J i r ω ∂law) ≤ 512*leakRoot J*(3/4:ℝ)^r := by
  rw [(cross_int J i r).2]
  have h := crossKernel_le (fun x y : Fin (n+1) => ∫ ω,(if x=y then 0 else amplitude J x y ω) ∂law)
    (Real.sqrt_nonneg _) (by norm_num : (0:ℝ)≤3/4) (by norm_num)
    (fun x y => by
      by_cases eq : x=y
      · simp [eq]
      · simp only [ite_eq_right eq]
        exact mean_orbital_amplitude_off J hJ small x y eq) i r
  exact h.trans_eq (by dsimp only [leakRoot]; ring)

private theorem inverse_spin_tail (J : ℝ) (ω : Disorder) (i : Fin (n+1)) (a : Fin 3) (r : ℕ) :
    tail (star (orbitalStart J 0 ω (n+1)).frame) i a r ≤ crossError J i r ω := by
  let v (k : Fin (n+1)) := -J⁻¹*ω k.val
  let U := dressing v
  have one : Rotation (star ((star U : unitaryGroup _ ℂ):Op (n+1))) (labeledBasis v)ᵀ := by
    simpa only [Unitary.coe_star,star_star] using rotation_dressing v
  have two : Rotation ((star U : unitaryGroup _ ℂ):Op (n+1)) (labeledBasis v)ᵀᵀ := by
    simpa only [U,Unitary.coe_star,transpose_transpose] using rotation_adjoint v
  have h := tail_le_crossSum_of_rotation (star U) _ one two i a r
  exact h.trans_eq (cross_congr_off (F := fun x y => |(labeledBasis v)ᵀ x y|)
    (G := fun x y => if x=y then 0 else amplitude J x y ω)
    (fun x y ne => by rw [ite_eq_right ne]; rfl) i r)

private theorem occupation_local_error (J : ℝ) (ω : Disorder) (i : Fin (n+1)) (r : ℕ) :
    let Q := orbitalZ ((freeRows J ω (n+1)).col i)
    ‖Q-localize (ball i r) Q‖ ≤ crossError J i r ω := by
  let v (k : Fin (n+1)) := -J⁻¹*ω k.val
  let U := dressing v
  have h : tail (star U) i 2 r≤crossError J i r ω := inverse_spin_tail J ω i 2 r
  have z : lbit (star U) i 2=orbitalZ ((freeRows J ω (n+1)).col i) := by
    simp only [lbit,Unitary.coe_star,star_star]
    exact rotate_site_z (rotation_dressing v) i
  rw [tail,z,MFI.opNorm_eq] at h
  exact h

/-- A common bound for the error of replacing each rotated site Z by its
partial trace onto a ball of prescribed radius. -/
theorem orbital_occupation_collar_law (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (i : Fin (n+1)) (r : ℕ) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω, let Q := orbitalZ ((freeRows J ω (n+1)).col i)
        ‖Q-localize (ball i r) Q‖≤E ω) ∧
      (∫ ω,E ω ∂law) ≤ 512*Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(3/4:ℝ)^r :=
  ⟨_,cross_meas ..,(cross_int ..).1,fun ω => occupation_local_error J ω i r,mean_cross J hJ small i r⟩

private def hopGuard (J Δ : ℝ) (x : Fin L) (r : ℕ) (ω : Disorder) :=
  |Δ| *(2*(∑ i∈ball x (r+1),crossError J i r ω) + 4*orbitalTail J x r ω)

private theorem hopGuard_meas (J Δ : ℝ) (x : Fin L) (r : ℕ) : Measurable (hopGuard J Δ x r) :=
  measurable_const.mul ((measurable_const.mul (Finset.measurable_fun_sum _ fun i _ => cross_meas J i r)).add
    (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ => measurable_amplitude J x k)))

private theorem hopGuard_integrable (J Δ : ℝ) (x : Fin L) (r : ℕ) : Integrable (hopGuard J Δ x r) law :=
  (((integrable_finsetSum _ fun i _ => (cross_int J i r).1).const_mul 2).add
    ((integrable_finsetSum _ fun k _ => integrable_amplitude J x k).const_mul 4)).const_mul _

private theorem mean_hopGuard (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (x : Fin (n+1)) (r : ℕ) :
    (∫ ω,hopGuard J Δ x r ω ∂law) ≤ |Δ| *((2*(r:ℝ)+3)*1024+32)*leakRoot J*(3/4:ℝ)^r := by
  have ci : Integrable (fun ω => ∑ i∈ball x (r+1),crossError J i r ω) law :=
    integrable_finsetSum _ fun i _ => (cross_int J i r).1
  have ti : Integrable (orbitalTail J x r) law := integrable_finsetSum _ fun k _ => integrable_amplitude J x k
  unfold hopGuard
  rw [integral_const_mul,integral_add (ci.const_mul 2) (ti.const_mul 4),integral_const_mul,integral_const_mul,
    integral_finsetSum _ fun i _ => (cross_int J i r).1]
  have h := Finset.sum_le_sum (s := ball x (r+1)) fun i _ => mean_cross J hJ small i r
  rw [Finset.sum_const,nsmul_eq_mul] at h
  have cnt : ((ball x (r+1)).card:ℝ) ≤ 2*(r:ℝ)+3 := by exact_mod_cast (MFI.card_ball_le x (r+1)).trans (by omega)
  have rb := h.trans (mul_le_mul_of_nonneg_right cnt (by dsimp [leakRoot]; positivity))
  have tail := tail_mean_small J hJ small x r
  change _≤8*leakRoot J*(3/4:ℝ)^r at tail
  calc
    _ ≤ |Δ| *(2*((2*(r:ℝ)+3)*(512*leakRoot J*(3/4:ℝ)^r))+4*(8*leakRoot J*(3/4:ℝ)^r)) := by gcongr
    _ = _ := by ring


private theorem ball_dist {x y : Fin L} {r : ℕ} : y∈ball x r ↔ Nat.dist x.val y.val≤r := by
  simp only [ball,Finset.mem_filter,Finset.mem_univ,true_and,Nat.dist]; omega

private theorem hop_local (J Δ : ℝ) (hJ : J≠0) (x : Fin (n+1)) (r : ℕ) (ω : Disorder) :
    ∃ A : Op (n+1), MFI.SupportedOn (ball x (2*r+1)) A ∧
      ‖flipPart x ((orbitalStart J Δ ω (n+1)).matrix-A)‖ ≤ hopGuard J Δ x r ω := by
  let H := (orbitalStart J Δ ω (n+1)).matrix
  let U := (orbitalStart J Δ ω (n+1)).frame
  let D := inEigenbasis U (BoundedMBL.hamiltonian J 0 (n+1) ω)
  let V := freeRows J ω (n+1)
  let Q (i : Fin (n+1)) := orbitalZ (V.col i)
  let P (i : Fin (n+1)) := localize (ball i r) (Q i)
  let W := ball x (r+1)
  let near (e : Fin n) := e.castSucc∈W ∧ e.succ∈W
  let B (e : Fin n) := Q e.castSucc*Q e.succ
  let A (e : Fin n) := if near e then P e.castSucc*P e.succ else 0
  let T := ∑ e : Fin n,(Δ:ℂ) • A e
  have supp (i : Fin (n+1)) (hi : i∈W) : MFI.SupportedOn (ball x (2*r+1)) (P i) := by
    apply (MFI.supportedOn_localize (ball i r) (Q i)).mono
    intro k hk; apply ball_dist.mpr
    have := ball_dist.mp hi
    have := ball_dist.mp hk
    have := Nat.dist.triangle_inequality x.val i.val k.val
    omega
  refine ⟨T,?_,?_⟩
  · intro k hk R
    apply Commute.sum_right
    intro e _
    apply Commute.smul_right
    dsimp only [A]
    split_ifs with h
    · exact (supp _ h.1 k hk R).mul_right (supp _ h.2 k hk R)
    · exact Commute.zero_right _
  have unit (i : Fin (n+1)) : ∑ k,(V k i)^2=1 := by simpa only [← sq,ite_true] using freeRows_columns J ω i i
  have qn i : ‖Q i‖≤1 := norm_orbitalZ _ (unit i)
  have pn i : ‖P i‖≤1 := by
    have h := Anderson.norm_localize_compl_le (ball i r)ᶜ (Q i)
    simpa only [compl_compl] using h.trans (qn i)
  let C (k : Fin (n+1)) := if k∈W then crossError J k r ω else 0
  let a (k : Fin (n+1)) := if k∈outside x r then amplitude J x k ω else 0
  let F (k : Fin (n+1)) := C k+2*a k
  have cn k : 0≤C k := by dsimp only [C]; split <;> first | apply cross_nn | exact le_rfl
  have an k : 0≤a k := by dsimp only [a]; split <;> first | apply abs_nonneg | exact le_rfl
  have bound (e : Fin n) : ‖flipPart x (B e-A e)‖ ≤ F e.castSucc+F e.succ := by
    by_cases h : near e
    · have diff : B e-A e=(Q e.castSucc-P e.castSucc)*Q e.succ+P e.castSucc*(Q e.succ-P e.succ) := by
        simp only [B,A,ite_eq_left h]; noncomm_ring
      have h₁ := (norm_mul_le (Q e.castSucc-P e.castSucc) (Q e.succ)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (qn _))
      have h₂ := (norm_mul_le (P e.castSucc) (Q e.succ-P e.succ)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (pn _))
      have b := (norm_flipPart x (B e-A e)).trans (diff ▸ (norm_add_le ..))
      have l : ‖Q e.castSucc-P e.castSucc‖ ≤ C e.castSucc := by simpa only [C,ite_eq_left h.1] using occupation_local_error J ω e.castSucc r
      have u : ‖Q e.succ-P e.succ‖ ≤ C e.succ := by simpa only [C,ite_eq_left h.2] using occupation_local_error J ω e.succ r
      dsimp only [F]
      linarith only [b,h₁.trans l,h₂.trans u,an e.castSucc,an e.succ]
    · have both : e.castSucc∈outside x r ∧ e.succ∈outside x r := by
        have mem (i : Fin (n+1)) : i∈outside x r ↔ r<Nat.dist x.val i.val := by simp [outside]
        rw [mem,mem]
        have near_eq : near e ↔ Nat.dist x.val e.castSucc.val≤r+1 ∧ Nat.dist x.val e.succ.val≤r+1 :=
          and_congr ball_dist ball_dist
        have miss := mt near_eq.mpr h
        simp only [Fin.val_castSucc,Fin.val_succ,Nat.dist] at miss ⊢
        omega
      have b := bond_flip _ _ (unit e.castSucc) (unit e.succ) x
      change ‖flipPart x (B e)‖ ≤ 2*(amplitude J x e.castSucc ω+amplitude J x e.succ ω) at b
      simp only [A,ite_eq_right h,sub_zero,F,a,ite_eq_left both.1,ite_eq_left both.2]
      linarith only [b,cn e.castSucc,cn e.succ]
  have diag : D.IsDiag := free_diagonal J hJ ω
  have eq : flipPart x (H-T)=flipPart x ((H-D)-T) := by
    ext s t
    by_cases h : s x=t x
    · simp [flipPart_apply,h]
    · simp [flipPart_apply,h,show D s t=0 from diag (fun e => h (congrFun e x))]
  have rot : H-D=∑ e,(Δ:ℂ) • B e := rotated_ising J Δ ω U V (rotation_dressing _)
  change ‖flipPart x (H-T)‖≤_
  rw [eq,rot,show (∑ e,(Δ:ℂ) • B e)-T=∑ e,(Δ:ℂ) • (B e-A e) by simp [T,smul_sub,Finset.sum_sub_distrib],flipPart_sum]
  have b (e : Fin n) : ‖(Δ:ℂ) • flipPart x (B e-A e)‖ ≤ |Δ| *(F e.castSucc+F e.succ) := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (bound e) (abs_nonneg Δ)
  have count (p : Fin n ↪ Fin (n+1)) : ∑ e,F (p e) ≤ ∑ k,F k := by
    rw [← Finset.sum_map]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => add_nonneg (cn k) (mul_nonneg (by norm_num) (an k))
  have tot := (norm_sum_le ..).trans (Finset.sum_le_sum (s := Finset.univ) fun e _ => b e)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at tot
  refine tot.trans ((mul_le_mul_of_nonneg_left (add_le_add (count Fin.castSuccEmb) (count (Fin.succEmb n))) (abs_nonneg _)).trans_eq ?_)
  simp only [F,C,a,W,hopGuard,orbitalTail,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_mem,Finset.univ_inter]
  ring

/-- One compactly supported hopping representative covers all transitions
changing x, with an exponentially small mean error on the entire flip part. -/
theorem local_hopping_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4) (x : Fin (n+1)) (r : ℕ) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω, ∃ A : Op (n+1), MFI.SupportedOn (ball x (2*r+1)) A ∧
        ‖flipPart x ((orbitalStart J Δ ω (n+1)).matrix-A)‖ ≤ E ω) ∧
      (∫ ω,E ω ∂law) ≤ |Δ| *((2*(r:ℝ)+3)*1024+32)*
        Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(3/4:ℝ)^r :=
  ⟨_,hopGuard_meas ..,hopGuard_integrable ..,hop_local J Δ hJ x r,mean_hopGuard J Δ hJ small x r⟩

/-- Physical padding for a quasi-local orbital Pauli. The same random error
works for every rotation, including rotations chosen using all fields. -/
theorem physical_padded_pauli_law (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (x : Fin (n+1)) (b r : ℕ) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω (P : unitaryGroup (Config (n+1)) ℂ) (a : Fin 3),
        tail (P*(orbitalStart J 0 ω (n+1)).frame) x a (b+r)≤2*tail P x a b+E ω) ∧
      (∫ ω,E ω ∂law) ≤ 8192*Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(3/4:ℝ)^r := by
  let F := (ball x (b+r))ᶜ
  let d (y : Fin (n+1)) := Nat.dist x.val y.val
  let k y := d y-(b+1)
  have far y (hy : y∈F) : b+r+1≤d y := by
    have no := Finset.mem_compl.mp hy
    have := mt ball_dist.mpr no
    dsimp [d]; omega
  have integ y : Integrable (fun ω => 2*crossError J y (k y) ω) law := (cross_int ..).1.const_mul 2
  refine ⟨fun ω => ∑ y∈F,2*crossError J y (k y) ω,Finset.measurable_fun_sum _ (fun y _ => measurable_const.mul (cross_meas ..)),
    integrable_finsetSum _ (fun y _ => integ y),?_,?_⟩
  · intro ω P a
    let U := (orbitalStart J 0 ω (n+1)).frame
    let B := lbit P x a
    let A := localize (ball x b) B
    let T := ball x (b+r)
    let Y := inEigenbasis (star U) B
    let Z := inEigenbasis (star U) A
    have eq : lbit (P*U) x a=Y := by simp [Y,B,lbit,inEigenbasis,Matrix.mul_assoc]
    have fix : localize (ball x b) A=A := localize_idem ..
    have close : ‖Y-Z‖=tail P x a b := by
      change ‖inEigenbasis (star U) B-inEigenbasis (star U) A‖=opNorm (B-A)
      rw [← inEigenbasis_sub,norm_inEigenbasis,MFI.opNorm_eq]
    have diff : ‖(Y-localize T Y)-(Z-localize T Z)‖ ≤ 2*tail P x a b := by
      rw [show (Y-localize T Y)-(Z-localize T Z)=(Y-Z)-localize T (Y-Z) by rw [Anderson.localize_sub]; abel]
      rw [← close]
      exact WeakLink.norm_sub_localize_le T (Y-Z)
    change opNorm (lbit (P*U) x a-localize T _)≤_
    rw [eq,MFI.opNorm_eq]
    apply (norm_le_norm_sub_add (Y-localize T Y) (Z-localize T Z)).trans
    apply add_le_add diff
    change ‖Z-localize T Z‖ ≤ _
    rw [← MFI.opNorm_eq]
    apply observableTail_le_sum' (star U) x (b+r) (fun y => 2*crossError J y (k y) ω) A
    intro y hy p
    have near := far y (Finset.mem_compl.mpr hy)
    have site := norm_bracket_lbit_le' (star U) x y p (n := k y) (by change k y+b<d y; dsimp [k]; omega) fix
    calc
      _ ≤ 2*‖A‖*tail (star U) y p (k y) := site
      _ ≤ 2*1*crossError J y (k y) ω := mul_le_mul (mul_le_mul_of_nonneg_left ((WeakLink.norm_localize_le ..).trans (WeakLink.norm_lbit_le_one P x a)) (by norm_num))
        (inverse_spin_tail J ω y p (k y)) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  · rw [integral_finsetSum _ (fun y _ => integ y)]
    simp_rw [integral_const_mul]
    let q := (3/4:ℝ)
    have eq (y) (hy : y∈F) : q^(k y)=q^(d y)/q^(b+1) := by
      apply (eq_div_iff (by dsimp [q]; positivity)).mpr
      rw [← pow_add,show k y+(b+1)=d y by have := far y hy; dsimp [k]; omega]
    have size : ∑ y∈F,q^(k y)≤8*q^r := by
      rw [Finset.sum_congr rfl eq,← Finset.sum_div]
      apply (div_le_iff₀ (by dsimp [q]; positivity)).mpr
      have sub : F ⊆ Finset.univ.filter (fun y : Fin (n+1) => b+r+1≤d y) :=
        fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,far y hy⟩
      have h := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun y => q^(d y)) sub (fun _ _ _ => by dsimp [q]; positivity)).trans
        (geometric_far (by norm_num : (0:ℝ)≤3/4) (by norm_num) x (b+r+1))
      exact h.trans_eq (by dsimp [q]; simp only [pow_add]; ring)
    have h := Finset.sum_le_sum (s := F) fun y _ => mul_le_mul_of_nonneg_left (mean_cross J hJ small y (k y)) (by norm_num : (0:ℝ)≤2)
    simp only [← Finset.mul_sum] at h ⊢
    exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left size (by unfold leakRoot; positivity : 0≤512*leakRoot J))
      (by norm_num : (0:ℝ)≤2)).trans_eq (by dsimp only [q,leakRoot]; ring))

/-- Return a collar-supported orbital Pauli to the physical spin frame.
The padding cost is independent of the collar radius and covers all
disorder-dependent supported unitaries and all three Paulis at once. -/
theorem physical_collar_pauli_law (J : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (x : Fin (n+1)) (b r : ℕ) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω (P : unitaryGroup (Config (n+1)) ℂ) (a : Fin 3),
        MFI.SupportedOn (ball x b) (lbit P x a) →
        tail (P*(orbitalStart J 0 ω (n+1)).frame) x a (b+r)≤E ω) ∧
      (∫ ω,E ω ∂law) ≤ 8192*Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*(3/4:ℝ)^r := by
  obtain ⟨E,me,mi,h,avg⟩ := physical_padded_pauli_law J hJ small x b r
  refine ⟨E,me,mi,?_,avg⟩
  intro ω P a supp
  have fix := WeakLink.localize_eq_of_commute _ _ fun i hi Q => (supp i hi Q).symm
  simpa only [tail,fix,sub_self,MFI.opNorm_eq,norm_zero,mul_zero,zero_add] using h ω P a

end BoundedMBL.FreeRotation
