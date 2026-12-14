import imbrie.ext.bounded_mbl.FrozenExterior

/-! # Exact interacting piece energies across pinned sites -/
open MBL Matrix
noncomputable section
namespace BoundedMBL.FrozenExterior
variable {L : ℕ} {A B : Finset (Fin L)}

/-- The two active sets are disjoint and no chain bond joins them. -/
def Separated (A B : Finset (Fin L)) := Disjoint A B ∧
  ∀ a ∈ A,∀ b ∈ B,Nat.dist a.val b.val≠1

private theorem Separated.symm (sep : Separated A B) : Separated B A :=
  ⟨sep.1.symm,fun b hb a ha => (Nat.dist_comm ..) ▸ sep.2 a ha b hb⟩

/-- Both pieces are active, and the complement is fixed to c. -/
def pieces (A B : Finset (Fin L)) (c : Config L) (s : Inner A × Inner B) :=
  fill A (fill B c s.2) s.1

private theorem commute_fill (sep : Separated A B) (c : Config L) (u : Inner A) (v : Inner B) :
    fill A (fill B c v) u=fill B (fill A c u) v := by
  funext k
  by_cases ha : k∈A
  · have hb : k∉B := Finset.disjoint_left.mp sep.1 ha
    simp [fill,ha,hb]
  · simp [fill,ha]

private theorem boundary_agree (sep : Separated A B) (c : Config L) (v w : Inner B) :
    ∀ k∈boundary A,fill B c v k=fill B c w k := by
  intro k hk
  obtain ⟨_,_,j,hj,adj⟩ := Finset.mem_filter.mp hk
  have h : k∉B := fun hb => sep.2 j hj k hb ((Nat.dist_comm ..).trans adj)
  simp [fill,h]

theorem two_changes (J Δ : ℝ) (ω : Disorder) (o : ℕ) (s t : Config L)
    (a b : Fin L) (ne : a≠b) (far : Nat.dist a.val b.val≠1)
    (ha : s a≠t a) (hb : s b≠t b) : boxHam J Δ ω o L s t=0 := by
  have st : s≠t := fun eq => ha (eq ▸ rfl)
  rw [boxHam_eq_zero_add_hopping J Δ ω o,Matrix.add_apply,boxHam_zero_diagonal,
    diagonal_apply_ne _ st,zero_add,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  unfold cutBond
  split_ifs with h
  · let l : Fin L := ⟨k.val+1,h⟩
    have kl : k≠l := by intro eq; have := congrArg Fin.val eq; dsimp [l] at this; omega
    have zero : hop k l s t=0 := by
      by_contra nz
      obtain ⟨_,eq⟩ := hop_labels _ _ kl s t nz
      have ends (j) (hj : s j≠t j) : j=k ∨ j=l := by
        by_contra! away
        exact hj (by rw [eq]; simp [Equiv.swap_apply_of_ne_of_ne away.1 away.2])
      have adj : Nat.dist k.val l.val=1 := by unfold Nat.dist; dsimp [l]; omega
      rcases ends a ha with ea|ea <;> rcases ends b hb with eb|eb
      · exact ne (ea.trans eb.symm)
      · exact far (by rw [ea,eb]; exact adj)
      · exact far (by rw [ea,eb,Nat.dist_comm]; exact adj)
      · exact ne (ea.trans eb.symm)
    change ((J:ℂ) • hop k l + ((0:ℝ):ℂ) • zz k l) s t=0
    simp [zero,Matrix.smul_apply]
  · rfl

/-- The physical Dirichlet matrix is the sum of the two piece matrices on
the tensor factors. Both retain their boundary ZZ fields. The reference
energy is subtracted once, so the exterior energy is counted once. -/
theorem pieces_entry (sep : Separated A B) (c : Config L) (a₀ : Inner A) (b₀ : Inner B)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (u u' : Inner A) (v v' : Inner B) :
    let H := boxHam J Δ ω o L
    let left := centered A (fill B c b₀) a₀ H
    let right := H.submatrix (fun w => pieces A B c (a₀,w)) (fun w => pieces A B c (a₀,w))
    H (pieces A B c (u,v)) (pieces A B c (u',v')) =
      (if v=v' then left u u' else 0)+(if u=u' then right v v' else 0) := by
  classical
  intro H left right
  by_cases bv : v=v'
  · subst v'
    have eq := congrFun (congrFun (centered_eq A (fill B c v) (fill B c b₀)
      (boundary_agree sep c v b₀) a₀ J Δ ω o) u) u'
    change centered A (fill B c v) a₀ H u u'=left u u' at eq
    simp only [centered,Matrix.sub_apply,submatrix_apply,Matrix.smul_apply,smul_eq_mul,one_apply,
      mul_ite,mul_one,mul_zero] at eq
    dsimp only [pieces,right,submatrix_apply]
    rw [ite_eq_left rfl,← eq]
    split_ifs <;> ring
  by_cases au : u=u'
  · subst u'
    have eq := congrFun (congrFun (centered_eq B (fill A c u) (fill A c a₀)
      (boundary_agree sep.symm c u a₀) b₀ J Δ ω o) v) v'
    simp only [centered,Matrix.sub_apply,submatrix_apply,Matrix.smul_apply,smul_eq_mul,one_apply,
      ite_eq_right bv,mul_zero,sub_zero] at eq
    simpa only [bv,↓reduceIte,zero_add,right,H,pieces,submatrix_apply,commute_fill sep] using eq
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp au
    obtain ⟨b,hb⟩ := Function.ne_iff.mp bv
    have n : a.val≠b.val := fun eq => (Finset.disjoint_left.mp sep.1 a.property) (eq ▸ b.property)
    have bOut : b.val∉A := Finset.disjoint_right.mp sep.1 b.property
    simp only [ite_eq_right au,ite_eq_right bv,add_zero]
    exact two_changes J Δ ω o _ _ a.val b.val n (sep.2 _ a.property _ b.property)
      (by simpa [pieces,fill,a.property] using ha)
      (by simpa [pieces,fill,bOut,b.property] using hb)

/-- The same exterior eigenvector pairs with every internal eigenvector.
Thus internal level differences survive arbitrary dynamics in the other
piece while the separating spins are pinned. -/
theorem pieces_eigenvector (sep : Separated A B) (c : Config L) (a₀ : Inner A) (b₀ : Inner B)
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (ψ : Inner A → ℂ) (φ : Inner B → ℂ) (e f : ℂ) :
    let H := boxHam J Δ ω o L
    let left := centered A (fill B c b₀) a₀ H
    let right := H.submatrix (fun w => pieces A B c (a₀,w)) (fun w => pieces A B c (a₀,w))
    left *ᵥ ψ=e • ψ → right *ᵥ φ=f • φ →
    (H.submatrix (pieces A B c) (pieces A B c)) *ᵥ (fun p => ψ p.1*φ p.2) =
      (e+f) • (fun p => ψ p.1*φ p.2) := by
  classical
  intro H left right hl hr
  funext ⟨u,v⟩
  have h1 : ∑ i,left u i*ψ i=e*ψ u := congrFun hl u
  have h2 : ∑ j,right v j*φ j=f*φ v := congrFun hr v
  change ∑ z : Inner A × Inner B,H (pieces A B c (u,v)) (pieces A B c z)*(ψ z.1*φ z.2)=_
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ i j,H (pieces A B c (u,v)) (pieces A B c (i,j)) =
    (if v=j then left u i else 0)+(if u=i then right v j else 0) from
    fun i j => pieces_entry sep c a₀ b₀ J Δ ω o u i v j]
  have rightSum (i : Inner A) : (∑ j, if u=i then right v j*(ψ i*φ j) else 0)=
      if u=i then ∑ j,right v j*(ψ i*φ j) else 0 := by by_cases eq : u=i <;> simp [eq]
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,rightSum]
  simp_rw [show ∀ i,left u i*(ψ i*φ v)=(left u i*ψ i)*φ v by intros; ring,
    show ∀ j,right v j*(ψ u*φ j)=ψ u*(right v j*φ j) by intros; ring]
  rw [← Finset.sum_mul,← Finset.mul_sum,h1,h2]
  change _ = (e+f)*(ψ u*φ v)
  ring

theorem separated_at_site (i : Fin L) : Separated (Finset.Iio i) (Finset.Ioi i) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro k hk hk'
    exact (Finset.mem_Iio.mp hk).asymm (Finset.mem_Ioi.mp hk')
  · intro k hk j hj
    have lo : k < i := Finset.mem_Iio.mp hk
    have hi : i < j := Finset.mem_Ioi.mp hj
    change k.val < i.val at lo
    change i.val < j.val at hi
    unfold Nat.dist; omega

private abbrev PinPieces (i : Fin L) := Inner (Finset.Iio i) × Inner (Finset.Ioi i)

private def restrictPieces (i : Fin L) (s : Config L) : PinPieces i :=
  (fun k => s k.val,fun k => s k.val)

private theorem restrict_fill (i : Fin L) (c : Config L) (p : PinPieces i) :
    restrictPieces i (pieces (Finset.Iio i) (Finset.Ioi i) c p)=p := by
  apply Prod.ext
  · funext k; simp only [pieces,restrictPieces,fill,dite_eq_left k.property]
  · funext k
    have out : k.val ∉ Finset.Iio i := Finset.disjoint_right.mp (separated_at_site i).1 k.property
    simp only [pieces,restrictPieces,fill,dite_eq_right out,dite_eq_left k.property]

theorem pieces_pin_value (i : Fin L) (c : Config L) (p : PinPieces i) :
    pieces (Finset.Iio i) (Finset.Ioi i) c p i=c i := by simp [pieces,fill]

theorem pieces_pin_injective (i : Fin L) (c : Config L) :
    Function.Injective (pieces (Finset.Iio i) (Finset.Ioi i) c) :=
  Function.LeftInverse.injective (restrict_fill i c)

private theorem fill_restrict (i : Fin L) (c s : Config L) (eq : s i=c i) :
    pieces (Finset.Iio i) (Finset.Ioi i) c (restrictPieces i s)=s := by
  funext k
  rcases lt_trichotomy k i with h|rfl|h
  · simp [pieces,restrictPieces,fill,h]
  · exact (pieces_pin_value ..).trans eq.symm
  · simp [pieces,restrictPieces,fill,h,h.asymm]

/-- Extend a wavefunction on the two pieces by zero outside the fixed spin sector. -/
def pinLift (i : Fin L) (c : Config L)
    (g : (Inner (Finset.Iio i) × Inner (Finset.Ioi i)) → ℂ) (s : Config L) : ℂ :=
  if s i=c i then g (restrictPieces i s) else 0

private theorem sum_fiber {M : Type*} [AddCommMonoid M] (i : Fin L) (c : Config L)
    (F : Config L → M) (off : ∀ s,s i≠c i → F s=0) :
    ∑ s,F s=∑ p : PinPieces i,F (pieces (Finset.Iio i) (Finset.Ioi i) c p) := by
  classical
  let f := pieces (Finset.Iio i) (Finset.Ioi i) c
  have inj : Function.Injective f := Function.LeftInverse.injective (restrict_fill i c)
  rw [← Finset.sum_image (s := Finset.univ) (g := f) (f := F) inj.injOn]
  apply (Finset.sum_subset (Finset.subset_univ _) _).symm
  intro s _ absent; apply off; intro eq
  exact absent (Finset.mem_image.mpr ⟨restrictPieces i s,Finset.mem_univ _,fill_restrict i c s eq⟩)

theorem pinLift_mass (i : Fin L) (c : Config L) (g : (Inner (Finset.Iio i) × Inner (Finset.Ioi i)) → ℂ) :
    ∑ s,‖pinLift i c g s‖^2=∑ p,‖g p‖^2 := by
  rw [sum_fiber i c _ (fun s out => by simp [pinLift,out])]
  simp only [pinLift,pieces_pin_value,ite_true,restrict_fill]

private theorem singleton_charge (i : Fin L) (s t : Config L) :
    blockCharge {i} s=blockCharge {i} t ↔ s i=t i := by
  simp only [blockCharge,Finset.sum_singleton]
  generalize s i=a
  generalize t i=b
  fin_cases a <;> fin_cases b <;> norm_num [Anderson.zsign]

/-- Exact product eigenstates in the physical box with the hopping through
one site removed. All exterior hopping and both adjacent ZZ terms remain.
One choice of the exterior eigenstate works for every interior eigenvalue. -/
theorem pinned_eigenvector (i : Fin L) (c : Config L) (a₀ : Inner (Finset.Iio i)) (b₀ : Inner (Finset.Ioi i))
    (J Δ : ℝ) (ω : Disorder) (o : ℕ) (ψ : Inner (Finset.Iio i) → ℂ) (φ : Inner (Finset.Ioi i) → ℂ)
    (e f : ℂ) :
    let A := Finset.Iio i
    let B := Finset.Ioi i
    let H := boxHam J Δ ω o L
    let left := centered A (fill B c b₀) a₀ H
    let right := H.submatrix (fun w => pieces A B c (a₀,w)) (fun w => pieces A B c (a₀,w))
    left *ᵥ ψ=e • ψ → right *ᵥ φ=f • φ →
    let χ := pinLift i c (fun p => ψ p.1*φ p.2)
    chargePinch {i} H *ᵥ χ=(e+f) • χ := by
  intro A B H left right hl hr χ
  let g (p : PinPieces i) := ψ p.1*φ p.2
  have eig := pieces_eigenvector (separated_at_site i) c a₀ b₀ J Δ ω o ψ φ e f hl hr
  funext s
  change ∑ t,chargePinch {i} H s t*χ t=(e+f)*χ s
  rw [sum_fiber i c _ (fun t out => by simp [χ,pinLift,out])]
  by_cases eq : s i=c i
  · have row := congrFun eig (restrictPieces i s)
    change ∑ p : PinPieces i,H (pieces A B c (restrictPieces i s)) (pieces A B c p)*g p=(e+f)*g (restrictPieces i s) at row
    rw [fill_restrict i c s eq] at row
    simpa only [chargePinch,Matrix.of_apply,singleton_charge,pieces_pin_value,eq,ite_true,χ,pinLift,restrict_fill,g,A,B] using row
  · simp only [chargePinch,Matrix.of_apply,singleton_charge,pieces_pin_value,ite_eq_right eq,zero_mul,χ,pinLift,mul_zero,Finset.sum_const_zero]

end BoundedMBL.FrozenExterior
