import imbrie.FirstRotation
import imbrie.SmallBlock

/-! # Compression to a frozen computational exterior -/

open MBL Matrix MeasureTheory
open scoped ENNReal

noncomputable section
namespace ImbrieModel.FrozenSector

/-- A contiguous subinterval in a finite laboratory box. -/
structure Interval (L n : ℕ) where
  start : ℕ
  fits : start + n ≤ L

variable {L n : ℕ}

def Interval.site (I : Interval L n) (i : Fin n) : Fin L :=
  ⟨I.start+i.val, by have := I.fits; omega⟩

private theorem Interval.site_injective (I : Interval L n) : Function.Injective I.site := by
  intro i j h
  apply Fin.ext
  have eq := congrArg Fin.val h
  change I.start+i.val = I.start+j.val at eq
  omega

def Interval.fill (I : Interval L n) (ext : Config L) (s : Config n) : Config L :=
  fun j => if h : I.start ≤ j.val ∧ j.val < I.start+n then s ⟨j.val-I.start,by omega⟩ else ext j

@[simp] theorem Interval.fill_site (I : Interval L n) (ext : Config L) (s : Config n) (i : Fin n) :
    I.fill ext s (I.site i) = s i := by
  have hi := i.isLt
  simp [Interval.fill, Interval.site, hi]

private theorem Interval.fill_injective (I : Interval L n) (ext : Config L) :
    Function.Injective (I.fill ext) := by
  intro s u eq
  funext j
  simpa only [I.fill_site ext] using congrFun eq (I.site j)

private theorem Interval.fill_flip (I : Interval L n) (ext : Config L) (s : Config n) (i : Fin n) :
    I.fill ext (flip s i) = flip (I.fill ext s) (I.site i) := by
  funext j
  by_cases hit : j = I.site i
  · subst j
    simp
  rw [flip_other _ hit]
  by_cases inside : I.start ≤ j.val ∧ j.val < I.start+n
  · have neq : (⟨j.val-I.start,by omega⟩ : Fin n) ≠ i := by
      intro e
      have val := congrArg Fin.val e
      change j.val-I.start=i.val at val
      exact hit (Fin.ext (by change j.val=I.start+i.val; omega))
    simp only [Interval.fill, dite_eq_left inside, flip_other _ neq]
  · simp only [Interval.fill, dite_eq_right inside]

def Interval.leftBit (I : Interval L n) (ext : Config L) : Fin 2 :=
  if h : 0 < I.start then ext ⟨I.start-1,by have := I.fits; omega⟩ else 0

def Interval.rightBit (I : Interval L n) (ext : Config L) : Fin 2 :=
  if h : I.start+n < L then ext ⟨I.start+n,h⟩ else 0

/-- The plus-boundary representation of the signed physical model. The two
exterior bond coefficients absorb the corresponding exterior spin signs. -/
def Interval.signedDisorder (I : Interval L n) (o : ℤ) (ω : Disorder) (ext : Config L) : Disorder :=
  (ω.1, ω.2.1, fun x => if x = o+(I.start:ℤ)-1 then bond ω x * spinSign (I.leftBit ext)
    else if x = o+(I.start:ℤ)+(n:ℤ)-1 then bond ω x * spinSign (I.rightBit ext)
    else bond ω x)

private theorem leftSpin_index (s : Config L) (k : Fin (L+1)) :
    leftSpin s k = if h : 0 < k.val then spinSign (s ⟨k.val-1,by have := k.isLt; omega⟩) else 1 := by
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [leftSpin]
  · simp [leftSpin]

private theorem rightSpin_index (s : Config L) (k : Fin (L+1)) :
    rightSpin s k = if h : k.val < L then spinSign (s ⟨k.val,h⟩) else 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp [rightSpin]
  · simp [rightSpin]

private theorem Interval.left_factor (I : Interval L n) (o : ℤ) (ω : Disorder) (ext : Config L)
    (s : Config n) (i : Fin n) :
    bond ω (o+((I.site i).val:ℤ)-1) * leftSpin (I.fill ext s) (I.site i).castSucc =
      bond (I.signedDisorder o ω ext) ((o+I.start)+(i.val:ℤ)-1) * leftSpin s i.castSucc := by
  have hi := i.isLt
  have atAddress : o+((I.site i).val:ℤ)-1 = o+(I.start:ℤ)+(i.val:ℤ)-1 := by
    simp [Interval.site, Nat.cast_add, add_assoc]
  rw [atAddress, leftSpin_index, leftSpin_index]
  simp only [Fin.val_castSucc, Interval.site]
  by_cases zero : i.val = 0
  · have nz : ¬0 < i.val := by omega
    rw [dite_eq_right nz]
    have field : bond (I.signedDisorder o ω ext) ((o+I.start)+(i.val:ℤ)-1) =
        bond ω (o+(I.start:ℤ)+(i.val:ℤ)-1) * spinSign (I.leftBit ext) := by
      simp [bond,Interval.signedDisorder,zero]
    rw [field, mul_one]
    congr 1
    by_cases start : 0 < I.start
    · have pos : 0 < I.start+i.val := by omega
      simp [pos, Interval.leftBit, start]
      congr 1
      have outside : ¬ (I.start ≤ I.start+i.val-1 ∧ I.start+i.val-1 < I.start+n) := by omega
      simp only [Interval.fill, dite_eq_right outside]
      congr 1
      exact Fin.ext (by change I.start+i.val-1=I.start-1; omega)
    · have pos : ¬0 < I.start+i.val := by omega
      simp [pos, Interval.leftBit, start, spinSign]
  · have iPos : 0 < i.val := by omega
    have sitePos : 0 < I.start+i.val := by omega
    simp [iPos, sitePos]
    have left : o+(I.start:ℤ)+(i.val:ℤ)-1 ≠ o+(I.start:ℤ)-1 := by omega
    have right : o+(I.start:ℤ)+(i.val:ℤ)-1 ≠ o+(I.start:ℤ)+(n:ℤ)-1 := by omega
    have inside : I.start≤I.start+i.val-1 ∧ I.start+i.val-1<I.start+n := by omega
    simp only [bond,Interval.signedDisorder, left,right,ite_false,Interval.fill,dite_eq_left inside]
    congr 3
    exact Fin.ext (by change I.start+i.val-1-I.start=i.val-1; omega)

private theorem Interval.right_factor (I : Interval L n) (o : ℤ) (ω : Disorder) (ext : Config L)
    (s : Config n) (i : Fin n) :
    bond ω (o+((I.site i).val:ℤ)) * rightSpin (I.fill ext s) (I.site i).succ =
      bond (I.signedDisorder o ω ext) ((o+I.start)+(i.val:ℤ)) * rightSpin s i.succ := by
  have hi := i.isLt
  have fit := I.fits
  have atAddress : o+((I.site i).val:ℤ) = o+(I.start:ℤ)+(i.val:ℤ) := by
    simp [Interval.site, Nat.cast_add, add_assoc]
  rw [atAddress, rightSpin_index, rightSpin_index]
  simp only [Fin.val_succ, Interval.site]
  by_cases last : i.val+1=n
  · have h : ¬i.val+1<n := by omega
    rw [dite_eq_right h]
    have nleft : o+(I.start:ℤ)+(n:ℤ)-1 ≠ o+(I.start:ℤ)-1 := by omega
    have on : o+(I.start:ℤ)+(i.val:ℤ) = o+(I.start:ℤ)+(n:ℤ)-1 := by omega
    have field : bond (I.signedDisorder o ω ext) ((o+I.start)+(i.val:ℤ)) =
        bond ω (o+(I.start:ℤ)+(i.val:ℤ)) * spinSign (I.rightBit ext) := by
      simp only [bond, Interval.signedDisorder, nleft, on, ite_false, ite_true]
    rw [field, mul_one]
    congr 1
    by_cases finish : I.start+n<L
    · have pos : I.start+i.val+1 < L := by omega
      simp [pos, Interval.rightBit, finish]
      congr 1
      have outside : ¬(I.start≤I.start+i.val+1 ∧ I.start+i.val+1<I.start+n) := by omega
      simp only [Interval.fill, dite_eq_right outside]
      congr 1
      exact Fin.ext (by change I.start+i.val+1=I.start+n; omega)
    · have pos : ¬I.start+i.val+1<L := by omega
      simp [pos, Interval.rightBit, finish, spinSign]
  · have inLocal : i.val+1<n := by omega
    have inBox : I.start+i.val+1<L := by omega
    simp [inLocal, inBox]
    have left : o+(I.start:ℤ)+(i.val:ℤ) ≠ o+(I.start:ℤ)-1 := by omega
    have right : o+(I.start:ℤ)+(i.val:ℤ) ≠ o+(I.start:ℤ)+(n:ℤ)-1 := by omega
    have inside : I.start≤I.start+i.val+1 ∧ I.start+i.val+1<I.start+n := by omega
    simp only [bond,Interval.signedDisorder,left,right,ite_false,Interval.fill,dite_eq_left inside]
    congr 3
    exact Fin.ext (by change I.start+i.val+1-I.start=i.val+1; omega)

private theorem Interval.bare_gap (I : Interval L n) (o : ℤ) (ω : Disorder) (ext : Config L)
    (s : Config n) (i : Fin n) :
    bareEnergy ω o (I.fill ext s) - bareEnergy ω o (I.fill ext (flip s i)) =
      bareEnergy (I.signedDisorder o ω ext) (o+I.start) s -
        bareEnergy (I.signedDisorder o ω ext) (o+I.start) (flip s i) := by
  rw [I.fill_flip ext s i, bareEnergy_flip_sub, bareEnergy_flip_sub, I.fill_site ext s i]
  have left := I.left_factor o ω ext s i
  have right := I.right_factor o ω ext s i
  have fld : field ω (o+((I.site i).val:ℤ)) =
      field (I.signedDisorder o ω ext) ((o+I.start)+(i.val:ℤ)) := by
    simp [field, Interval.site, Interval.signedDisorder, Nat.cast_add, add_assoc]
  rw [fld, left, right]

/-- The scalar left by the frozen spins and all bonds between frozen spins.
It is normalized using the all-plus reference configuration on the interval. -/
def Interval.exteriorScalar (I : Interval L n) (o : ℤ) (ω : Disorder) (ext : Config L) : ℝ :=
  bareEnergy ω o (I.fill ext 0) -
    bareEnergy (I.signedDisorder o ω ext) (o+I.start) (0 : Config n)

theorem Interval.bare_split (I : Interval L n) (o : ℤ) (ω : Disorder) (ext : Config L)
    (s : Config n) :
    bareEnergy ω o (I.fill ext s) =
      bareEnergy (I.signedDisorder o ω ext) (o+I.start) s + I.exteriorScalar o ω ext := by
  let e (v : Config n) := bareEnergy ω o (I.fill ext v) -
    bareEnergy (I.signedDisorder o ω ext) (o+I.start) v
  have const : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ v, e (flip v i) = e v := by
    intro i _ v
    dsimp only [e]
    linarith only [I.bare_gap o ω ext v i]
  have eq := eq_of_core_flip_invariant Finset.univ const s 0 (by simp)
  change e s = e 0 at eq
  change bareEnergy ω o (I.fill ext s) =
    bareEnergy (I.signedDisorder o ω ext) (o+I.start) s + e 0
  dsimp only [e] at eq
  linarith only [eq]

private theorem Interval.transverse_split (I : Interval L n) (γ : ℝ) (o : ℤ) (ω : Disorder)
    (ext : Config L) (s u : Config n) :
    (∑ j : Fin L, flipTerm γ ω o j (I.fill ext s) (I.fill ext u)) =
      ∑ i : Fin n, flipTerm γ (I.signedDisorder o ω ext) (o+I.start) i s u := by
  classical
  let S := (Finset.univ : Finset (Fin n)).image I.site
  have off (j : Fin L) (hj : j ∉ S) :
      flipTerm γ ω o j (I.fill ext s) (I.fill ext u) = 0 := by
    have out : ¬(I.start ≤ j.val ∧ j.val < I.start+n) := by
      intro inside
      apply hj
      let k : Fin n := ⟨j.val-I.start,by omega⟩
      refine Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Fin.ext ?_⟩
      change I.start+(j.val-I.start)=j.val
      omega
    have dest : I.fill ext u ≠ flip (I.fill ext s) j := by
      intro e
      have val := congrFun e j
      simp only [flip_same, Interval.fill, dite_eq_right out] at val
      generalize ext j = b at val
      fin_cases b <;> norm_num at val
    change (((γ * transverse ω (o + (j.val : ℤ)) : ℝ) : ℂ) •
      siteOp j (pauli 0)) (I.fill ext s) (I.fill ext u) = _
    rw [FirstRotation.transverse_entry]
    exact ite_eq_right (show I.fill ext u ≠ Function.update (I.fill ext s) j (1-I.fill ext s j) from dest)
  have cut : (∑ j : Fin L, flipTerm γ ω o j (I.fill ext s) (I.fill ext u)) =
      ∑ j ∈ S, flipTerm γ ω o j (I.fill ext s) (I.fill ext u) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun j _ out => off j out
  rw [cut, Finset.sum_image (fun _ _ _ _ h => I.site_injective h)]
  apply Finset.sum_congr rfl
  intro i _
  have dest : I.fill ext u = flip (I.fill ext s) (I.site i) ↔ u = flip s i := by
    rw [← I.fill_flip ext s i]
    exact I.fill_injective ext |>.eq_iff
  have dest' : I.fill ext u =
      Function.update (I.fill ext s) (I.site i) (1-I.fill ext s (I.site i)) ↔
        u = Function.update s i (1-s i) := dest
  simp only [flipTerm, FirstRotation.transverse_entry, dest']
  have amp : transverse ω (o+((I.site i).val:ℤ)) =
      transverse (I.signedDisorder o ω ext) ((o+I.start)+(i.val:ℤ)) := by
    simp [transverse, Interval.signedDisorder, Interval.site, Nat.cast_add, add_assoc]
  rw [amp]

/-- Principal submatrix with the complementary computational spins frozen. -/
def Interval.compress (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ) (ext : Config L) : Op n :=
  (boxHam γ ω o L).submatrix (I.fill ext) (I.fill ext)

/-- Frozen compression is the signed physical interval, up to an exterior
scalar. For an empty interval both sides are scalar operators by definition. -/
theorem Interval.compress_eq (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ) (ext : Config L) :
    I.compress γ ω o ext = boxHam γ (I.signedDisorder o ω ext) (o+I.start) n +
      (I.exteriorScalar o ω ext : ℂ) • (1 : Op n) := by
  ext s u
  have diag : bareDiagonal ω o L (I.fill ext s) (I.fill ext u) =
      bareDiagonal (I.signedDisorder o ω ext) (o+I.start) n s u +
        ((I.exteriorScalar o ω ext : ℂ) • (1 : Op n)) s u := by
    classical
    by_cases eq : s=u
    · subst u
      simp only [bareDiagonal, diagonal_apply_eq, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
        mul_one, ← Complex.ofReal_add]
      exact congrArg Complex.ofReal (I.bare_split o ω ext s)
    · have neq : I.fill ext s ≠ I.fill ext u := fun h => eq (I.fill_injective ext h)
      simp [bareDiagonal, diagonal_apply_ne _ neq, diagonal_apply_ne _ eq, Matrix.one_apply_ne eq]
  simp only [Interval.compress, Matrix.submatrix_apply, boxHam, Matrix.add_apply, Matrix.sum_apply]
  rw [diag, I.transverse_split γ o ω ext s u]
  abel

theorem Interval.signedDisorder_plus (I : Interval L n) (o : ℤ) (ω : Disorder) (ext : Config L)
    (left : I.leftBit ext = 0) (right : I.rightBit ext = 0) :
    I.signedDisorder o ω ext = ω := by
  rcases ω with ⟨h,g,J⟩
  unfold Interval.signedDisorder
  congr 2
  funext j
  split_ifs <;> simp [bond, left,right,spinSign]

/-- With neutral induced boundary spins the represented interval uses the
original disorder, not a sign-transformed marginal law. -/
theorem Interval.compress_plus (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (ext : Config L) (left : I.leftBit ext = 0) (right : I.rightBit ext = 0) :
    I.compress γ ω o ext = boxHam γ ω (o+I.start) n +
      (I.exteriorScalar o ω ext : ℂ) • (1 : Op n) := by
  rw [I.compress_eq, I.signedDisorder_plus o ω ext left right]

private theorem inEigenbasis_add_scalar (U : unitaryGroup (Config n) ℂ)
    (A : Op n) (c : ℝ) :
    MBL.Imbrie.inEigenbasis U (A+(c:ℂ) • (1:Op n)) =
      MBL.Imbrie.inEigenbasis U A+(c:ℂ) • (1:Op n) := by
  unfold MBL.Imbrie.inEigenbasis
  rw [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    show (U : Op n)*star (U : Op n)=1 from Unitary.coe_mul_star_self U]

private theorem gap_add_scalar {A : Op n} {δ : ℝ} (pos : 0 < δ)
    (h : HeavyTail.HasGap A δ) (c : ℝ) :
    HeavyTail.HasGap (A+(c:ℂ) • (1:Op n)) δ := by
  obtain ⟨hA,sep⟩ := h
  let B := A+(c:ℂ) • (1:Op n)
  have hB : B.IsHermitian :=
    hA.add (BoundedMBL.isHermitian_real_smul c Matrix.isHermitian_one)
  let U := star hB.eigenvectorUnitary
  have hdiagB : MBL.Imbrie.inEigenbasis U B = diagonal (fun i => (hB.eigenvalues i : ℂ)) := by
    have h := hB.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [U, MBL.Imbrie.inEigenbasis, Function.comp_def] using h
  have hdiagA : MBL.Imbrie.inEigenbasis U A = diagonal (fun i => ((hB.eigenvalues i-c : ℝ) : ℂ)) := by
    dsimp only [B] at hdiagB
    rw [inEigenbasis_add_scalar] at hdiagB
    calc
      _ = MBL.Imbrie.inEigenbasis U A + (c:ℂ) • (1:Op n) - (c:ℂ) • (1:Op n) :=
        (add_sub_cancel_right _ _).symm
      _ = _ := by
        rw [hdiagB]
        ext i j
        by_cases h : i=j
        · subst j
          simp [Matrix.smul_apply, Matrix.sub_apply]
        · simp [Matrix.smul_apply, Matrix.sub_apply, diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  obtain ⟨e, eig, sep', _⟩ := HeavyTail.diag_levels hA U _ hdiagA pos sep
  have value (i : Config n) : e i = hB.eigenvalues i-c := Complex.ofReal_injective (eig i)
  refine ⟨hB, fun i j ne => ?_⟩
  have g := sep' i j ne
  rwa [value, value, show ∀ a b : ℝ, (a-c)-(b-c)=a-b by intros; ring] at g

/-- Scalar translation preserves every positive minimum-gap test, counted
with multiplicity. The scalar may vary with the sample and exterior. -/
theorem hasGap_add_scalar_iff (A : Op n) (c : ℝ) {δ : ℝ} (pos : 0 < δ) :
    HeavyTail.HasGap (A+(c:ℂ) • (1:Op n)) δ ↔ HeavyTail.HasGap A δ := by
  constructor
  · intro h
    have back := gap_add_scalar pos h (-c)
    simpa [neg_smul, add_assoc] using back
  · exact fun h => gap_add_scalar pos h c

theorem Interval.compress_plus_hasGap_iff (I : Interval L n) (γ : ℝ) (ω : Disorder) (o : ℤ)
    (ext : Config L) (left : I.leftBit ext = 0) (right : I.rightBit ext = 0)
    {δ : ℝ} (pos : 0 < δ) :
    HeavyTail.HasGap (I.compress γ ω o ext) δ ↔ HeavyTail.HasGap (boxHam γ ω (o+I.start) n) δ := by
  rw [I.compress_plus γ ω o ext left right]
  exact hasGap_add_scalar_iff _ _ pos

/-- The unconditional small-gap price also controls the event that any
chosen frozen exterior has neutral induced boundaries and a small gap.
No conditional independence or measurability of the selector is required. -/
theorem Interval.law_adaptive_neutral_compression_failure (I : Interval L n) (P : DisorderLaw)
    {γ ν C δ : ℝ} (lla : LLA P γ ν C) (pos : 0 < δ) (o : ℤ) (exterior : Disorder → Config L) :
    law P {ω | I.leftBit (exterior ω) = 0 ∧ I.rightBit (exterior ω) = 0 ∧
      ¬HeavyTail.HasGap (I.compress γ ω o (exterior ω)) δ} ≤ ENNReal.ofReal (δ^ν*C^n) := by
  refine (measure_mono (t := {ω | ¬HeavyTail.HasGap (boxHam γ ω (o+I.start) n) δ}) ?_).trans
    (lla (o+I.start) n δ pos)
  rintro ω ⟨left,right,bad⟩
  exact fun h => bad ((I.compress_plus_hasGap_iff γ ω o (exterior ω) left right pos).mpr h)

end ImbrieModel.FrozenSector
