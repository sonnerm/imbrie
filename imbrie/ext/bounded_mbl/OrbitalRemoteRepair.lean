import imbrie.ext.bounded_mbl.OrbitalBlockSplit

/-! # A block repair stable under arbitrary subsequent rotations outside its collar -/

open MBL Matrix MeasureTheory MBL.Imbrie MBL.LightCone BoundedRG.Jacobi
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedMBL.FreeRotation
variable {L n : ℕ}

theorem supported_dephase {S W : Finset (Fin L)} {A : Op L} (supp : MFI.SupportedOn W A) :
    MFI.SupportedOn W (dephase S A) := by
  have eq := dephase_freeze W S A
  rw [freeze_eq_of_supported supp] at eq
  rw [eq]
  change MFI.SupportedOn W (lift W _)
  rw [← lift_fixed]
  exact MFI.supportedOn_localize _ _

private theorem inner_control {S W : Finset (Fin L)} {A : Op L} (supp : MFI.SupportedOn W A) :
    ControlledOn S W (dephase Sᶜ A) := by
  refine ⟨?_,supported_dephase supp⟩
  rintro s t ⟨i,hi,ne⟩
  have no : ¬∀ j∈Sᶜ,s j=t j := fun eq => ne (eq i (Finset.mem_compl.mpr hi))
  simp only [dephase,Matrix.of_apply,ite_eq_right no]

private theorem supported_agree {W : Finset (Fin L)} {A : Op L} (supp : MFI.SupportedOn W A)
    {s t : Config L} (nz : A s t≠0) : ∀ i∉W,s i=t i := by
  have fix := WeakLink.localize_eq_of_commute A W fun j hj P => (supp j hj P).symm
  exact fun i hi => by_contra fun ne => nz (fixed_apply_eq_zero fix hi ne)

private theorem dephase_supported_near {S W T : Finset (Fin L)} {A : Op L} (supp : MFI.SupportedOn W A)
    (collar : W \ S ⊆ T) (dis : Disjoint S T) : dephase T A=dephase Sᶜ A := by
  ext s t
  by_cases nz : A s t=0
  · simp [dephase,nz]
  have out := supported_agree supp nz
  have eq : (∀ i∈T,s i=t i) ↔ ∀ i∈Sᶜ,s i=t i := by
    constructor
    · intro same i hi; by_cases w : i∈W
      · exact same i (collar (Finset.mem_sdiff.mpr ⟨w,Finset.mem_compl.mp hi⟩))
      · exact out i w
    · intro same i hi
      exact same i (Finset.mem_compl.mpr (fun h => Finset.disjoint_left.mp dis h hi))
  simp only [dephase,Matrix.of_apply,eq]

private theorem dephase_fixed_ext {S : Finset (Fin L)} {C : Op L} (supp : MFI.SupportedOn Sᶜ C) :
    dephase S C=C := by
  ext s t
  by_cases z : C s t=0
  · simp [dephase,z]
  have same : ∀ i∈S,s i=t i := fun i hi => supported_agree supp z i (by simpa using hi)
  simp only [dephase,Matrix.of_apply,ite_eq_left same]

theorem dephase_fixed_diag (S : Finset (Fin L)) {D : Op L} (diag : D.IsDiag) : dephase S D=D := by
  ext s t; by_cases h : s=t
  · subst t; simp [dephase]
  · simp [dephase,diag h]

private theorem disjoint_fixed {S W : Finset (Fin L)} {A : Op L} (U : unitaryGroup (Config L) ℂ)
    (supp : MFI.SupportedOn W A) (us : MFI.SupportedOn S (U:Op L)) (dis : Disjoint S W) :
    inEigenbasis U A=A := by
  have comm := commute_of_fixed_disjoint dis
    (WeakLink.localize_eq_of_commute _ _ fun i hi P => (us i hi P).symm)
    (WeakLink.localize_eq_of_commute _ _ fun i hi P => (supp i hi P).symm)
  rw [inEigenbasis,comm.eq,Matrix.mul_assoc,show (U:Op L)*star (U:Op L)=1 from Unitary.coe_mul_star_self U,mul_one]

theorem sector_sum (S : Finset (Fin L)) (A B : Op L) : dephase S (A+B)=dephase S A+dephase S B := by
  ext s t; by_cases h : ∀ i∈S,s i=t i
  · simp only [dephase,Matrix.of_apply,Matrix.add_apply,ite_eq_left h]
  · simp only [dephase,Matrix.of_apply,Matrix.add_apply,ite_eq_right h,add_zero]

theorem sector_sub (S : Finset (Fin L)) (A B : Op L) : dephase S (A-B)=dephase S A-dephase S B := by
  ext s t; by_cases h : ∀ i∈S,s i=t i
  · simp only [dephase,Matrix.of_apply,Matrix.sub_apply,ite_eq_left h]
  · simp only [dephase,Matrix.of_apply,Matrix.sub_apply,ite_eq_right h,sub_zero]

/-- The same gate works for every exterior basis. Only the error of the
full operator splitting can regenerate an internal transition. -/
private theorem repair_split {S W : Finset (Fin L)} (incl : S ⊆ W)
    {X A B : Op L} (herm : A.IsHermitian) (sa : MFI.SupportedOn W A) (sb : MFI.SupportedOn Sᶜ B) :
    ∃ U : unitaryGroup (Config L) ℂ, ControlledOn S W U ∧
      ∀ V : unitaryGroup (Config L) ℂ, MFI.SupportedOn Wᶜ (V:Op L) →
        ∀ T : Finset (Fin L), W \ S ⊆ T → Disjoint S T →
          let Y := dephase T (inEigenbasis (V*U) X)
          ‖Y-dephase S Y‖ ≤ 2*‖X-(A+B)‖ := by
  obtain ⟨U,ctrl,diagA⟩ := exists_controlled_diagonalizer (inner_control (S := S) sa) (dephase_hermitian _ herm)
  have fixes : preservesExterior S U := fun s t nz i hi => by_contra fun ne => nz (ctrl.flips s t ⟨i,hi,ne⟩)
  refine ⟨U,ctrl,?_⟩
  intro V vs T collar dis Y
  have commute := commute_of_fixed_disjoint (disjoint_compl_left (a := W))
    (WeakLink.localize_eq_of_commute _ _ fun i hi P => (vs i hi P).symm)
    (WeakLink.localize_eq_of_commute _ _ fun i hi P => (ctrl.support i hi P).symm)
  have order : V*U=U*V := Subtype.ext commute.eq
  have frame (H : Op L) : inEigenbasis (V*U) H=inEigenbasis U (inEigenbasis V H) := by
    rw [order]; simp only [inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
  let C := dephase T (inEigenbasis V B)
  have bs : MFI.SupportedOn Sᶜ (inEigenbasis V B) := supported_conjugate vs sb (Or.inl (Finset.compl_subset_compl.mpr incl))
  have cs : MFI.SupportedOn Sᶜ C := supported_dephase bs
  have cc : ControlledOn Wᶜ Sᶜ C := by
    refine ⟨?_,cs⟩
    rintro s t ⟨i,hi,ne⟩
    by_contra nz
    have w : i∈W := by simpa using hi
    by_cases h : i∈S
    · exact ne (supported_agree cs nz i (by simpa using h))
    · have it := collar (Finset.mem_sdiff.mpr ⟨w,h⟩)
      have no : ¬∀ j∈T,s j=t j := fun a => ne (a i it)
      exact nz (ite_eq_right no)
  have uc := ctrl.commute cc disjoint_compl_right disjoint_compl_left
  have cf : inEigenbasis U C=C := by
    rw [inEigenbasis,uc.eq,Matrix.mul_assoc,show (U:Op L)*star (U:Op L)=1 from Unitary.coe_mul_star_self U,mul_one]
  have add (Y : unitaryGroup (Config L) ℂ) (H K : Op L) :
      inEigenbasis Y (H+K)=inEigenbasis Y H+inEigenbasis Y K := by simp only [inEigenbasis,mul_add,add_mul]
  let D := dephase T (inEigenbasis (V*U) (A+B))
  have reads : preservesExterior Tᶜ U := fun s t nz i hi =>
    fixes s t nz i (fun h => Finset.disjoint_left.mp dis h (by simpa using hi))
  have Dfixed : dephase S D=D := by
    have dt : dephase T (inEigenbasis U (inEigenbasis V (A+B)))=
        inEigenbasis U (dephase T (inEigenbasis V (A+B))) := by
      simpa only [compl_compl] using dephase_rotate Tᶜ U reads (inEigenbasis V (A+B))
    have form : D=inEigenbasis U (dephase Sᶜ A)+C := by
      dsimp only [D]
      rw [frame,dt,add,disjoint_fixed V sa vs disjoint_compl_left,sector_sum,dephase_supported_near sa collar dis,
        add,show dephase T (inEigenbasis V B)=C from rfl,cf]
    change (inEigenbasis U (dephase Sᶜ A)).IsDiag at diagA
    rw [form,sector_sum,dephase_fixed_diag S diagA,dephase_fixed_ext cs]
  have err : ‖Y-D‖≤‖X-(A+B)‖ := by
    dsimp only [Y,D]
    rw [← sector_sub,← inEigenbasis_sub]
    exact (dephase_norm ..).trans_eq (norm_inEigenbasis ..)
  have other : ‖D-dephase S Y‖≤‖Y-D‖ := by
    calc
      _ = ‖dephase S D-dephase S Y‖ := by rw [Dfixed]
      _ ≤ ‖D-Y‖ := by rw [← sector_sub]; apply dephase_norm
      _ = _ := norm_sub_rev ..
  linarith only [norm_sub_le_norm_sub_add_norm_sub Y D (dephase S Y),err,other]

/-- Simultaneous over every remote rotation after the repair, and every
exterior configuration. Neither the number nor the angles of the remote
gates enter the estimate. -/
theorem remote_block_repair_law (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (S W : Finset (Fin (n+1))) (nonempty : S.Nonempty) (r : ℕ)
    (collar : ∀ x∈S,ball x (2*r+2) ⊆ W) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω, ∃ U : unitaryGroup (Config (n+1)) ℂ, ControlledOn S W U ∧
        ∀ V : unitaryGroup (Config (n+1)) ℂ, MFI.SupportedOn Wᶜ (V:Op (n+1)) →
          ∀ T : Finset (Fin (n+1)), W \ S ⊆ T → Disjoint S T →
            let Y := dephase T (inEigenbasis (V*U) (orbitalStart J Δ ω (n+1)).matrix)
            ‖Y-dephase S Y‖≤2*E ω) ∧
      (∫ ω,E ω ∂law) ≤ 2048*|Δ| *Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*
        S.card*(2*(r:ℝ)+11)*(3/4:ℝ)^r := by
  obtain ⟨E,me,hi,split,mean⟩ := orbital_block_split J Δ hJ small S W nonempty r collar
  refine ⟨E,me,hi,?_,mean⟩
  intro ω
  obtain ⟨A,B,ha,sa,sb,err⟩ := split ω
  obtain ⟨U,ctrl,good⟩ := repair_split (X := (orbitalStart J Δ ω (n+1)).matrix)
    (fun i hi => collar i hi (by simp [ball])) ha sa sb
  refine ⟨U,ctrl,?_⟩
  intro V vs T hT dis
  exact (good V vs T hT dis).trans (mul_le_mul_of_nonneg_left err (by norm_num))

/-- A supported gate can enlarge a support only when its window meets it. -/
def gateSupportStep (W S : Finset (Fin L)) := if Disjoint W S then S else S∪W

def backwardSupport (W : ℕ → Finset (Fin L)) : ℕ → Finset (Fin L) → Finset (Fin L)
  | 0,S => S
  | m+1,S => backwardSupport W m (gateSupportStep (W m) S)

def forwardSupport (W : ℕ → Finset (Fin L)) : ℕ → Finset (Fin L) → Finset (Fin L)
  | 0,S => S
  | m+1,S => gateSupportStep (W m) (forwardSupport W m S)

private theorem propagate_split (W : ℕ → Finset (Fin L)) (G : ℕ → unitaryGroup (Config L) ℂ)
    (m : ℕ) (supp : ∀ j < m,MFI.SupportedOn (W j) (G j:Op L)) (S N : Finset (Fin L))
    {A B : Op L} (near : MFI.SupportedOn N A) (far : MFI.SupportedOn (backwardSupport W m S)ᶜ B) :
    MFI.SupportedOn (forwardSupport W m N) (inEigenbasis (frameProduct G m) A) ∧
    MFI.SupportedOn Sᶜ (inEigenbasis (frameProduct G m) B) := by
  induction m generalizing S with
  | zero => simpa [frameProduct,forwardSupport,backwardSupport,inEigenbasis] using And.intro near far
  | succ m ih =>
    obtain ⟨an,bf⟩ := ih (fun j hj => supp j (by omega)) (gateSupportStep (W m) S) far
    have gs := supp m (by omega)
    have frame (X : Op L) : inEigenbasis (frameProduct G (m+1)) X=
        inEigenbasis (G m) (inEigenbasis (frameProduct G m) X) := by
      simp only [frameProduct,inEigenbasis,Submonoid.coe_mul,star_mul,Matrix.mul_assoc]
    rw [frame,frame]
    constructor
    · unfold forwardSupport gateSupportStep
      split_ifs with dis
      · exact supported_conjugate gs an (Or.inr dis)
      · exact supported_conjugate gs (an.mono Finset.subset_union_left) (Or.inl Finset.subset_union_right)
    · unfold gateSupportStep at bf
      split_ifs at bf with dis
      · exact supported_conjugate gs bf (Or.inl (fun k hk => Finset.mem_compl.mpr (Finset.disjoint_left.mp dis hk)))
      · have away : Disjoint (W m) (S∪W m)ᶜ := Finset.disjoint_left.mpr fun k hk hit =>
          (Finset.mem_compl.mp hit) (Finset.mem_union_right _ hk)
        exact (supported_conjugate gs bf (Or.inr away)).mono (Finset.compl_subset_compl.mpr Finset.subset_union_left)

/-- Rebuild a block in the current interacting frame after an arbitrary
finite history of overlapping gates. The same random error covers every
history whose backward and forward supports fit the prescribed regions. -/
theorem orbital_repair_after_history (J Δ : ℝ) (hJ : J≠0) (small : spinRate J≤1/4)
    (F N : Finset (Fin (n+1))) (nonempty : F.Nonempty) (r : ℕ)
    (collar : ∀ x∈F,ball x (2*r+2) ⊆ N) :
    ∃ E : Disorder → ℝ, Measurable E ∧ Integrable E law ∧
      (∀ ω (m : ℕ) (windows : ℕ → Finset (Fin (n+1))) (G : ℕ → unitaryGroup (Config (n+1)) ℂ)
        (S W : Finset (Fin (n+1))),
        (∀ j < m,MFI.SupportedOn (windows j) (G j:Op (n+1))) →
        backwardSupport windows m S ⊆ F → forwardSupport windows m N ⊆ W → S ⊆ W →
        ∃ U : unitaryGroup (Config (n+1)) ℂ, ControlledOn S W U ∧
          ∀ V : unitaryGroup (Config (n+1)) ℂ, MFI.SupportedOn Wᶜ (V:Op (n+1)) →
            ∀ T : Finset (Fin (n+1)), W \ S ⊆ T → Disjoint S T →
              let X := inEigenbasis (frameProduct G m) (orbitalStart J Δ ω (n+1)).matrix
              let Y := dephase T (inEigenbasis (V*U) X)
              ‖Y-dephase S Y‖≤2*E ω) ∧
      (∫ ω,E ω ∂law) ≤ 2048*|Δ| *Real.sqrt (32*spinPrefactor J 0*(1-spinRate J)⁻¹^2*spinRate J)*
        F.card*(2*(r:ℝ)+11)*(3/4:ℝ)^r := by
  obtain ⟨E,me,hi,split,mean⟩ := orbital_block_split J Δ hJ small F N nonempty r collar
  refine ⟨E,me,hi,?_,mean⟩
  intro ω m windows G S W supp back front incl
  let P := frameProduct G m
  let X := (orbitalStart J Δ ω (n+1)).matrix
  obtain ⟨A,B,herm,sa,sb,err⟩ := split ω
  obtain ⟨an,bf⟩ := propagate_split windows G m supp S N sa (sb.mono (Finset.compl_subset_compl.mpr back))
  obtain ⟨U,ctrl,repair⟩ := repair_split (X := inEigenbasis P X) incl
    (isHermitian_inEigenbasis (U := P) herm) (an.mono front) bf
  refine ⟨U,ctrl,?_⟩
  intro V vs T pins dis
  have h := repair V vs T pins dis
  have add : inEigenbasis P A+inEigenbasis P B=inEigenbasis P (A+B) := by simp only [inEigenbasis,mul_add,add_mul]
  change _ ≤ 2*‖inEigenbasis P X-(inEigenbasis P A+inEigenbasis P B)‖ at h
  rw [add,← inEigenbasis_sub,norm_inEigenbasis] at h
  exact h.trans (mul_le_mul_of_nonneg_left err (by norm_num))

end BoundedMBL.FreeRotation
