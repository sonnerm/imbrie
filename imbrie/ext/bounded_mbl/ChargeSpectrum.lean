import imbrie.ext.bounded_mbl.BlockCharge
import imbrie.ext.weak_link.Eigen

/-! # Exact spectral labels for transfers between charge sectors -/

open MBL Matrix MBL.Imbrie MeasureTheory
open scoped ENNReal

noncomputable section
namespace BoundedMBL

variable {L : ℕ}

/-- Suppress the matrix entries transferring magnetization across S. -/
def chargePinch (S : Finset (Fin L)) (H : Op L) : Op L :=
  Matrix.of fun s t => if blockCharge S s=blockCharge S t then H s t else 0

section Sectors
variable {κ : Type*} [DecidableEq κ]

/-- Suppress off-diagonal blocks of a finite sector decomposition. -/
def sectorPinch (q₀ : Config L → κ) (H : Op L) : Op L :=
  Matrix.of fun s t => if q₀ s = q₀ t then H s t else 0

private abbrev SectorLabel (q₀ : Config L → κ) := ↥(Finset.univ.image q₀)

private def label (q₀ : Config L → κ) (s : Config L) : SectorLabel q₀ :=
  ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩

private abbrev Fiber (q₀ : Config L → κ) (q : SectorLabel q₀) := {s : Config L // label q₀ s=q}

private def subHam (q₀ : Config L → κ) (H : Op L) (q : SectorLabel q₀) : Matrix (Fiber q₀ q) (Fiber q₀ q) ℂ :=
  H.submatrix Subtype.val Subtype.val

def sectorEigen (q₀ : Config L → κ) (H : Op L) (hH : H.IsHermitian) (s : Config L) :=
  (hH.submatrix (Subtype.val : Fiber q₀ (label q₀ s) → Config L)).eigenvalues ⟨s,rfl⟩

theorem sectorFrame (q₀ : Config L → κ) (H : Op L) (hH : H.IsHermitian) :
    ∃ U : unitaryGroup (Config L) ℂ,
      (∀ s t,q₀ s ≠ q₀ t → (U:Op L) s t=0) ∧
      inEigenbasis U (sectorPinch q₀ H)=diagonal (fun s => (sectorEigen q₀ H hH s:ℂ)) := by
  let e := (Equiv.sigmaFiberEquiv (label q₀)).symm
  let h (q : SectorLabel q₀) : (subHam q₀ H q).IsHermitian := hH.submatrix _
  let V (q : SectorLabel q₀) := star (h q).eigenvectorUnitary
  let W := blockDiagonal' (fun q => (V q : Matrix (Fiber q₀ q) (Fiber q₀ q) ℂ))
  have unit : W ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff,star_eq_conjTranspose]
    unfold W
    rw [blockDiagonal'_conjTranspose,← blockDiagonal'_mul]
    convert blockDiagonal'_one (m' := Fiber q₀) (α := ℂ) using 2
    funext q
    exact Unitary.coe_mul_star_self (V q)
  let U : unitaryGroup (Config L) ℂ := ⟨W.submatrix e e,submatrix_equiv_mem_unitary.mpr unit⟩
  refine ⟨U,?_,?_⟩
  · intro s t ne
    change W ⟨label q₀ s,⟨s,rfl⟩⟩ ⟨label q₀ t,⟨t,rfl⟩⟩=0
    exact blockDiagonal'_apply_ne _ _ _ (fun eq => ne (congrArg Subtype.val eq))
  · have eq : sectorPinch q₀ H=(blockDiagonal' (subHam q₀ H)).submatrix e e := by
      apply (submatrix_injective e.symm.surjective e.symm.surjective)
      ext ⟨r,a⟩ ⟨q,b⟩
      simp only [submatrix_apply,Equiv.apply_symm_apply]
      change (if q₀ a.val=q₀ b.val then H a.val b.val else 0)=_
      by_cases same : r=q
      · subst q
        have same' := congrArg Subtype.val (a.property.trans b.property.symm)
        rw [ite_eq_left (show q₀ a.val=q₀ b.val from same'),blockDiagonal'_apply_eq]
        rfl
      · have ne : q₀ a.val ≠ q₀ b.val := fun eq =>
          same (a.property.symm.trans ((Subtype.ext eq).trans b.property))
        rw [ite_eq_right ne,blockDiagonal'_apply_ne _ _ _ same]
    have dg (q : SectorLabel q₀) :
        (V q).val * subHam q₀ H q * star (V q).val=diagonal (fun i => ((h q).eigenvalues i:ℂ)) :=
      (h q).conjStarAlgAut_star_eigenvectorUnitary
    have adj : star (U:Op L)=(blockDiagonal' (fun q => star (V q).val)).submatrix e e := by
      change star (W.submatrix e e)=_
      rw [star_eq_conjTranspose,conjTranspose_submatrix]
      unfold W
      rw [blockDiagonal'_conjTranspose]
      rfl
    unfold inEigenbasis
    rw [eq,adj]
    change W.submatrix e e * _ * _=_
    rw [submatrix_mul_equiv,submatrix_mul_equiv]
    unfold W
    rw [← blockDiagonal'_mul,← blockDiagonal'_mul]
    simp only [dg,blockDiagonal'_diagonal,submatrix_diagonal_equiv]
    rfl

theorem measurable_sectorEigen_family {Ω : Type*} [MeasurableSpace Ω] (q₀ : Config L → κ) (H : Ω → Op L)
    (herm : ∀ ω, (H ω).IsHermitian) (entries : ∀ a b, Measurable (fun ω => H ω a b))
    (s : Config L) : Measurable (fun ω => sectorEigen q₀ (H ω) (herm ω) s) :=
  WeakLink.measurable_eigenvalues (fun ω => subHam q₀ (H ω) (label q₀ s))
    (fun ω => (herm ω).submatrix _) (fun a b => entries a.val b.val) ⟨s,rfl⟩

theorem measurable_sectorEigen (q₀ : Config L → κ) (H : Disorder → Op L)
    (herm : ∀ ω, (H ω).IsHermitian) (entries : ∀ a b, Measurable (fun ω => H ω a b))
    (s : Config L) : Measurable (fun ω => sectorEigen q₀ (H ω) (herm ω) s) :=
  measurable_sectorEigen_family q₀ H herm entries s

end Sectors

/-- Subtract the field at an anchor in S from every field of S. -/
def centerFields (S : Finset (Fin L)) (o : ℕ) (i : Fin L) (ω : Disorder) :=
  shiftFields (regionFields o S) (-(ω (o+i.val))) ω

theorem center_shift (S : Finset (Fin L)) (o : ℕ) (i : Fin L) (hi : i ∈ S)
    (ω : Disorder) (h : ℝ) :
    centerFields S o i (shiftFields (regionFields o S) h ω)=centerFields S o i ω := by
  funext j
  by_cases hj : j ∈ regionFields o S <;> simp [centerFields,shiftFields,mem_regionFields,hi,hj]

theorem measurable_centerFields (S : Finset (Fin L)) (o : ℕ) (i : Fin L) :
    Measurable (centerFields S o i) := by
  apply Measurable.of_eval
  intro j
  by_cases hj : j ∈ regionFields o S <;> simp [centerFields,shiftFields,hj] <;> fun_prop

/-- Label the exact spectrum sector by sector after centering the physical
fields. The anchor term restores the physical energies in every sector. -/
def chargeEnergy (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (ω : Disorder) (s : Config L) :=
  sectorEigen (blockCharge S) _ (boxHam_isHermitian J Δ (centerFields S o i ω) o L) s + ω (o+i.val)*blockCharge S s

theorem chargeEnergy_shift (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S)
    (ω : Disorder) (h : ℝ) (s : Config L) :
    chargeEnergy J Δ o S i (shiftFields (regionFields o S) h ω) s=
      chargeEnergy J Δ o S i ω s+h*blockCharge S s := by
  unfold chargeEnergy
  simp only [center_shift S o i hi,shiftFields,mem_regionFields,hi,ite_true]
  ring

theorem measurable_chargeEnergy (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (s : Config L) :
    Measurable (fun ω => chargeEnergy J Δ o S i ω s) := by
  apply Measurable.add _ ((measurable_pi_apply _).mul measurable_const)
  exact (measurable_sectorEigen (blockCharge S) (fun ω => boxHam J Δ ω o L)
    (fun ω => boxHam_isHermitian ..) (fun a b => measurable_sweep_entry (fun _ => id)
      (fun _ => 0) J Δ o 0 a b) s).comp (measurable_centerFields S o i)

theorem chargeEnergy_exact (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (ω : Disorder) :
    ∃ U : unitaryGroup (Config L) ℂ,
      (∀ s t,blockCharge S s ≠ blockCharge S t → (U:Op L) s t=0) ∧
      inEigenbasis U (chargePinch S (boxHam J Δ ω o L))=
        diagonal (fun s => (chargeEnergy J Δ o S i ω s:ℂ)) := by
  let H := boxHam J Δ ω o L
  let H₀ := boxHam J Δ (centerFields S o i ω) o L
  let q (s : Config L) : ℂ := (ω (o+i.val)*blockCharge S s:ℝ)
  have recover : H=H₀+diagonal q := by
    have eq := boxHam_shiftFields J Δ o S (-(ω (o+i.val))) ω
    change H₀=H+_ at eq
    rw [eq,add_assoc]
    suffices diagonal (fun s => ((-(ω (o+i.val))*blockCharge S s:ℝ):ℂ))+diagonal q=0 by rw [this,add_zero]
    rw [diagonal_add]
    simp [q]
  have pin : chargePinch S H=chargePinch S H₀+diagonal q := by
    rw [recover]
    ext s t
    by_cases eq : s=t
    · subst t; simp [chargePinch]
    · simp [chargePinch,diagonal_apply_ne _ eq]
  obtain ⟨U,off,diag⟩ := sectorFrame (blockCharge S) H₀ (boxHam_isHermitian ..)
  change inEigenbasis U (chargePinch S H₀) = _ at diag
  have comm : Commute (U:Op L) (diagonal q) := by
    ext s t
    rw [mul_diagonal,diagonal_mul]
    by_cases eq : blockCharge S s=blockCharge S t
    · simp [q,eq,mul_comm]
    · simp [off s t eq]
  refine ⟨U,off,?_⟩
  change inEigenbasis U (chargePinch S H)=_
  rw [pin]
  unfold inEigenbasis at diag ⊢
  rw [mul_add,add_mul,diag,comm.eq,mul_assoc (diagonal q),show (U:Op L)*star (U:Op L)=1 from Unitary.coe_mul_star_self U,mul_one,diagonal_add]
  simp only [chargeEnergy,Complex.ofReal_add,q,H₀]

/-- Exact sector energies after arbitrary internal resonances obey a window
law proportional to region size and inverse transferred charge. -/
theorem law_exact_charge_gap (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (i : Fin L) (hi : i ∈ S)
    (s t : Config L) (ne : blockCharge S s ≠ blockCharge S t) (c ε : ℝ) (he : 0 ≤ ε) :
    law {ω | |chargeEnergy J Δ o S i ω s-chargeEnergy J Δ o S i ω t-c| ≤ ε} ≤
      ENNReal.ofReal (S.card*ε/|blockCharge S s-blockCharge S t|) := by
  have sec (ω h) := fun u => chargeEnergy_shift J Δ o S i hi ω h u
  simpa only [regionFields,Finset.card_map] using law_window_of_block_secant (regionFields o S)
    (fun ω => chargeEnergy J Δ o S i ω s-chargeEnergy J Δ o S i ω t)
    ((measurable_chargeEnergy ..).sub (measurable_chargeEnergy ..)) (sub_ne_zero.mpr ne)
    (fun ω h => by rw [sec ω h s,sec ω h t]; ring) c ε he

theorem hop_labels (a b : Fin L) (ab : a ≠ b) (s t : Config L) (nz : hop a b s t ≠ 0) :
    s a ≠ s b ∧ t=s ∘ Equiv.swap a b := by
  simp only [hop,Matrix.add_apply,Anderson.siteOp_mul_siteOp_apply ab] at nz
  split_ifs at nz with outside
  · have ends : s a ≠ s b ∧ t a=s b ∧ t b=s a := by
      generalize s a=x at nz ⊢
      generalize s b=y at nz ⊢
      generalize t a=z at nz ⊢
      generalize t b=w at nz ⊢
      fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> simp [pauli] at *
    refine ⟨ends.1,?_⟩
    funext j
    by_cases ja : j=a
    · subst j; simpa using ends.2.1
    by_cases jb : j=b
    · subst j; simpa using ends.2.2
    simpa [Equiv.swap_apply_of_ne_of_ne ja jb] using (outside j ja jb).symm
  · simp at nz

theorem chargePinch_hop (S : Finset (Fin L)) (a b : Fin L) (ab : a ≠ b) :
    chargePinch S (hop a b)=if (a ∈ S ↔ b ∈ S) then hop a b else 0 := by
  ext s t
  by_cases zero : hop a b s t=0
  · split_ifs <;> simp [chargePinch,zero]
  obtain ⟨active,rfl⟩ := hop_labels a b ab s t zero
  by_cases internal : a ∈ S ↔ b ∈ S
  · simp [chargePinch,internal,blockCharge_swap_preserved S a b internal s]
  · have ne : blockCharge S s ≠ blockCharge S (s ∘ Equiv.swap a b) := by
      intro eq
      have d := charge_swap_sub S a b s
      rw [← eq,sub_self] at d
      have sign : (Anderson.zsign (s a)).re ≠ (Anderson.zsign (s b)).re := by
        generalize s a=x at active ⊢
        generalize s b=y at active ⊢
        fin_cases x <;> fin_cases y <;> norm_num [Anderson.zsign] at *
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp_all <;> exact sign (by linarith)
    simp [chargePinch,internal,ne]

/-- Exact sectors of the block magnetization coincide with removing XX and
YY hoppings across the boundary of S. All original ZZ bonds are retained. -/
theorem chargePinch_boxHam (J Δ : ℝ) (o : ℕ) (S : Finset (Fin L)) (ω : Disorder) :
    chargePinch S (boxHam J Δ ω o L)=boxHam 0 Δ ω o L+
      ∑ k : Fin L,if hk : k.val+1 < L then
        if (k ∈ S ↔ (⟨k.val+1,hk⟩ : Fin L) ∈ S) then cutBond J 0 k else 0 else 0 := by
  have lin (A B : Op L) : chargePinch S (A+B)=chargePinch S A+chargePinch S B := by
    ext s t; by_cases eq : blockCharge S s=blockCharge S t <;> simp [chargePinch,eq]
  have sum (V : Fin L → Op L) : chargePinch S (∑ k,V k)=∑ k,chargePinch S (V k) := by
    ext s t; by_cases eq : blockCharge S s=blockCharge S t <;> simp [chargePinch,Matrix.sum_apply,eq]
  have diag : chargePinch S (boxHam 0 Δ ω o L)=boxHam 0 Δ ω o L := by
    rw [boxHam_zero_diagonal]
    ext s t; by_cases eq : s=t
    · subst t; simp [chargePinch]
    · simp [chargePinch,diagonal_apply_ne _ eq]
  rw [boxHam_eq_zero_add_hopping J Δ,lin,sum,diag]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val+1 < L
  · let b : Fin L := ⟨k.val+1,hk⟩
    have ne : k ≠ b := by intro h; have := congrArg Fin.val h; dsimp [b] at this; omega
    have scale (r : ℂ) (X : Op L) : chargePinch S (r • X)=r • chargePinch S X := by
      ext s t; by_cases eq : blockCharge S s=blockCharge S t <;> simp [chargePinch,eq]
    simp only [cutBond,hk,↓reduceDIte,Complex.ofReal_zero,zero_smul,add_zero,scale]
    change (J:ℂ) • chargePinch S (hop k b) = if (k ∈ S ↔ b ∈ S) then (J:ℂ) • hop k b else 0
    rw [chargePinch_hop S k b ne]
    split_ifs <;> simp
  · ext s t; simp [chargePinch,cutBond,hk]

end BoundedMBL
