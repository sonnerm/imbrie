import imbrie.ext.bounded_rg.Iteration
import imbrie.ext.properties.light_cone.Local

/-! # A local test for a repeated Jacobi step

Remove the scalar part of each two-level Hamiltonian. Approximate the resulting
matrix by a window operator and diagonalize its pairs using the same gate on
all exterior configurations. The discarded squared mass bounds the residual
without any inverse gap, including at exact degeneracy.
-/

open MBL MBL.Imbrie MBL.LightCone Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace BoundedRG.Jacobi
open BoundedMBL

variable {L : ℕ}

def insideMask (d : Config L) (W : Finset (Fin L)) := ∀ i ∉ W, d i=0

def pairMean (d : Config L) (H : Op L) (s : Config L) := (H s s+H (s+d) (s+d))/2

def centered (d : Config L) (H : Op L) : Op L :=
  pinch d H - diagonal (pairMean d H)

private theorem paired_pinch (d : Config L) (H : Op L) : Paired d (pinch d H) :=
  fun s t ne => by simp [pinch,sectorPinch,ne]

theorem centered_paired (d : Config L) (H : Op L) : Paired d (centered d H) := by
  intro s t ne
  have st : s ≠ t := fun eq => ne (congrArg _ eq)
  simp [centered,paired_pinch d H s t ne,diagonal_apply_ne _ st]

theorem centered_hermitian (d : Config L) (H : Op L) (herm : H.IsHermitian) :
    (centered d H).IsHermitian := by
  apply IsHermitian.sub
  · ext s t
    by_cases eq : pairLabel d s=pairLabel d t
    · simp [pinch,sectorPinch,eq,Matrix.conjTranspose_apply,herm.apply]
    · simp [pinch,sectorPinch,eq,Ne.symm eq,Matrix.conjTranspose_apply]
  · rw [IsHermitian,diagonal_conjTranspose]
    congr 1
    funext s
    simp [pairMean,herm.apply]

theorem mean_fixed (d : Config L) (H : Op L) (U : unitaryGroup (Config L) ℂ)
    (paired : Paired d U) : inEigenbasis U (diagonal (pairMean d H)) = diagonal (pairMean d H) := by
  let D := diagonal (pairMean d H)
  have comm : (U : Op L)*D=D*(U : Op L) := by
    ext s t
    rw [mul_diagonal,diagonal_mul]
    by_cases eq : pairLabel d s=pairLabel d t
    · rcases (pairLabel_eq ..).mp eq with rfl | rfl
      · exact mul_comm ..
      · have back : s+d+d=s := by
          funext i; change s i+d i+d i=s i; generalize s i=a; generalize d i=b
          fin_cases a <;> fin_cases b <;> decide
        simp only [pairMean,back,add_comm (H (s+d) (s+d)) (H s s)]
        exact mul_comm ..
    · simp [paired _ _ eq]
  change (U : Op L)*D*star (U:Op L)=D
  rw [comm,Matrix.mul_assoc,show (U:Op L)*star (U:Op L)=1 from Unitary.coe_mul_star_self U,mul_one]

def split (W : Finset (Fin L)) :=
  Equiv.piEquivPiSubtypeProd (fun j => j ∈ W) (fun _ => Fin 2)

abbrev Inner (W : Finset (Fin L)) := {j // j ∈ W} → Fin 2
def lift (W : Finset (Fin L)) (A : Matrix (Inner W) (Inner W) ℂ) : Op L :=
  (blockDiagonal (fun _ => A)).submatrix (split W) (split W)

theorem lift_apply (W : Finset (Fin L)) (A : Matrix (Inner W) (Inner W) ℂ) (s t : Config L) :
    lift W A s t = if ∀ i ∉ W, s i=t i then A (fun i => s i) (fun i => t i) else 0 := by
  have eq : (split W s).2 = (split W t).2 ↔ ∀ i ∉ W, s i=t i :=
    ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun e => funext fun i => e _ i.2⟩
  simp only [lift,submatrix_apply,blockDiagonal_apply,eq]
  rfl

theorem lift_fixed (W : Finset (Fin L)) (A : Matrix (Inner W) (Inner W) ℂ) :
    localize W (lift W A) = lift W A := by
  ext s t
  have on (u w : Config L) : (fun i : {j // j ∈ W} => splice W u w i)=fun i : {j // j ∈ W} => u i :=
    funext fun i => by simp [splice,i.2]
  have out (w : Config L) (i : Fin L) (hi : i ∉ W) : splice W s w i=splice W t w i := by simp [splice,hi]
  by_cases eq : ∀ i ∉ W,s i=t i
  · rw [localize,Matrix.of_apply,ite_eq_left eq,lift_apply,ite_eq_left eq]
    have entry (w : Config L) : lift W A (splice W s w) (splice W t w) = A (fun i => s i) (fun i => t i) := by
      rw [lift_apply,ite_eq_left (out w),on,on]
    simp only [entry,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    push_cast
    rw [← mul_pow,inv_mul_cancel₀ (two_ne_zero),one_pow,one_mul]
  · simp [localize,lift_apply,eq]

theorem lift_mul (W : Finset (Fin L)) (A B : Matrix (Inner W) (Inner W) ℂ) :
    lift W (A*B) = lift W A * lift W B := by simp [lift,submatrix_mul_equiv,← blockDiagonal_mul]

theorem lift_star (W : Finset (Fin L)) (A : Matrix (Inner W) (Inner W) ℂ) :
    lift W (star A) = star (lift W A) := by
  simp [lift,Matrix.star_eq_conjTranspose,conjTranspose_submatrix,blockDiagonal_conjTranspose]

theorem lift_one (W : Finset (Fin L)) : lift W 1 = 1 := by
  unfold lift
  change (blockDiagonal (1 : ({i // i ∉ W} → Fin 2) → Matrix (Inner W) (Inner W) ℂ)).submatrix _ _ = _
  rw [blockDiagonal_one,submatrix_one_equiv]

/-- A single physical gate diagonalizes the local paired model on every
exterior sector. Its width includes the sites controlling the rotation. -/
theorem local_pair_gate (d : Config L) (W : Finset (Fin L)) (within : insideMask d W)
    (A : Op L) (herm : A.IsHermitian) (pair : Paired d A) (localA : localize W A=A) :
    ∃ U : unitaryGroup (Config L) ℂ, Paired d U ∧ MFI.SupportedOn W (U : Op L) ∧
      (inEigenbasis U A).IsDiag := by
  classical
  let emb (x : Inner W) := (split W).symm (x,0)
  have on (x : Inner W) (i : {j // j ∈ W}) : emb x i = x i :=
    congrFun (congrArg Prod.fst ((split W).apply_symm_apply (x,0))) i
  have out (x : Inner W) (i : Fin L) (hi : i ∉ W) : emb x i = 0 :=
    congrFun (congrArg Prod.snd ((split W).apply_symm_apply (x,0))) ⟨i,hi⟩
  let B := A.submatrix emb emb
  have rep : lift W B = A := by
    ext s t
    rw [lift_apply]
    split_ifs with st
    · apply fixed_apply_congr localA
      · intro i hi; exact on _ ⟨i,hi⟩
      · intro i hi; exact on _ ⟨i,hi⟩
      · intro i hi; rw [out _ i hi,out _ i hi]
      · exact st
    · push Not at st
      obtain ⟨i,hi,ne⟩ := st
      exact (fixed_apply_eq_zero localA hi ne).symm
  let q (x : Inner W) := pairLabel d (emb x)
  obtain ⟨V,⟨e,diag⟩,vpair⟩ := HeavyTail.exists_ctrl_diag B (herm.submatrix emb) q
    (fun s t ne => pair _ _ ne)
  let U : unitaryGroup (Config L) ℂ := ⟨lift W (V : Matrix _ _ ℂ),by
    rw [mem_unitaryGroup_iff,← lift_star,← lift_mul]
    exact (congrArg (lift W) (show (V : Matrix (Inner W) (Inner W) ℂ)*star (V : Matrix (Inner W) (Inner W) ℂ)=1 from Unitary.coe_mul_star_self V)).trans (lift_one W)⟩
  refine ⟨U,?_,?_,?_⟩
  · intro s t ne
    change lift W _ s t = 0
    rw [lift_apply]
    split_ifs with st
    · apply vpair
      intro eq
      apply ne
      rcases (pairLabel_eq ..).mp eq with eq | eq
      · apply (pairLabel_eq ..).mpr ∘ Or.inl
        funext i
        by_cases hi : i ∈ W
        · simpa only [on _ ⟨i,hi⟩] using congrFun eq i
        · exact (st i hi).symm
      · apply (pairLabel_eq ..).mpr ∘ Or.inr
        funext i
        by_cases hi : i ∈ W
        · simpa only [Pi.add_apply,on _ ⟨i,hi⟩] using congrFun eq i
        · simpa [within i hi] using (st i hi).symm
    · rfl
  · change MFI.SupportedOn W (lift W _)
    rw [← lift_fixed W (V : Matrix _ _ ℂ)]
    exact MFI.supportedOn_localize _ _ 
  · change (lift W _ * A * star (lift W _)).IsDiag
    rw [← rep,← lift_star,← lift_mul,← lift_mul,diag]
    intro s t ne
    rw [lift_apply]
    split_ifs with st
    · apply diagonal_apply_ne
      intro eq
      exact ne (funext fun i => if hi : i ∈ W then congrFun eq ⟨i,hi⟩ else st i hi)
    · rfl

theorem offMass_add_diag (A : Op L) (v : Config L → ℂ) : offMass (A+diagonal v) = offMass A := by
  rw [offMass_sum,offMass_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  by_cases eq : s=t <;> simp [offEntry,eq,diagonal_apply_ne]

/-- The squared error in the local traceless pair model bounds the surviving
pair mass. Only that error, measured before the gate, enters the test. -/
theorem gate_of_local_model (H : Op L) (d : Config L)
    (W : Finset (Fin L)) (interval : Interval W) (within : insideMask d W)
    (A : Op L) (hermA : A.IsHermitian) (pair : Paired d A) (localA : localize W A=A) :
    ∃ G : Gate L, G.window=W ∧ G.mask=d ∧
      pairedMass d (inEigenbasis G.rotation H) ≤ mass (centered d H-A) := by
  obtain ⟨U,up,loc,diag⟩ := local_pair_gate d W within A hermA pair localA
  refine ⟨⟨d,W,U,interval,up,loc⟩,rfl,rfl,?_⟩
  change pairedMass d (inEigenbasis U H) ≤ _
  rw [← offMass_pinch,pinch_rotate d U up]
  have diff : inEigenbasis U (centered d H-A) =
      inEigenbasis U (pinch d H)-diagonal (pairMean d H)-inEigenbasis U A := by
    rw [inEigenbasis_sub,centered,inEigenbasis_sub,mean_fixed d H U up]
  have eq : inEigenbasis U (pinch d H) = inEigenbasis U (centered d H-A) +
      diagonal (fun s => pairMean d H s + (inEigenbasis U A) s s) := by
    rw [diff,show diagonal (fun s => pairMean d H s + (inEigenbasis U A) s s) = diagonal (pairMean d H) + diagonal (Matrix.diag (inEigenbasis U A)) from (Matrix.diagonal_add _ _).symm,diag.diagonal_diag]
    abel
  rw [eq,offMass_add_diag,offMass,mass_rotate]
  exact sub_le_self _ (Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _)

theorem paired_localize (d : Config L) (W : Finset (Fin L)) (within : insideMask d W)
    (A : Op L) (paired : Paired d A) : Paired d (localize W A) := by
  intro s t ne
  rw [localize,Matrix.of_apply]
  split_ifs with st
  · suffices h : ∀ w : Config L, A (splice W s w) (splice W t w)=0 by simp [h]
    intro w
    apply paired
    intro eq
    apply ne
    rcases (pairLabel_eq ..).mp eq with eq | eq
    · apply (pairLabel_eq ..).mpr ∘ Or.inl
      funext i
      by_cases hi : i ∈ W
      · simpa [splice,hi] using congrFun eq i
      · exact (st i hi).symm
    · apply (pairLabel_eq ..).mpr ∘ Or.inr
      funext i
      by_cases hi : i ∈ W
      · simpa [splice,hi] using congrFun eq i
      · simpa [within i hi] using (st i hi).symm
  · rfl

/-- A test directly on the current Hamiltonian. Center the two-by-two blocks
and average over the exterior. The squared error of this explicit window
projection gives an upper bound for the range of the next accepted gate. -/
theorem nextGate_le_window (H : Op L) (herm : H.IsHermitian) (d : Config L)
    (W : Finset (Fin L)) (interval : Interval W) (within : insideMask d W)
    (small : mass (centered d H - localize W (centered d H)) ≤
      pairedMass d H - pairedMass (peakMask H) H/2) :
    (nextGate H herm).window.card ≤ W.card := by
  let A := localize W (centered d H)
  have fixA : localize W A=A := WeakLink.localize_eq_of_commute A W fun j hj P =>
    (MFI.supportedOn_localize W (centered d H) j hj P).symm
  obtain ⟨G,gw,gd,err⟩ := gate_of_local_model H d W interval within A
    (MBL.IsHermitian.localize (centered_hermitian d H herm) W) (paired_localize d W within _ (centered_paired d H)) fixA
  rw [← gw]
  apply nextGate_shortest
  unfold Passes
  rw [descent_identity _ _ G.paired,gd]
  linarith [err.trans small]

end BoundedRG.Jacobi
