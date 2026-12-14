import imbrie.TerminalLocality
import imbrie.TerminalCoreRepair
import imbrie.BlockComparison

/-! # Stopping with separated cores of arbitrary internal spacing -/

noncomputable section
open MBL MBL.Imbrie MBL.LightCone MeasureTheory Matrix BoundedMBL BoundedMBL.Multiscale
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Multiscale

/-- The diagonal and pending terms at the stopping scale can be grouped
into Hermitian core operators and a diagonal background. A control spin
may be shared. Each mobile spin is absent from every other core's window. -/
structure TerminalDecomposition {L : ℕ} (paid : Hulls L) (K : Op L) where
  Index : Type
  cores : List Index
  nodup : cores.Nodup
  mobile : Index → Region L
  window : Index → Region L
  term : Index → Op L
  background : Config L → ℝ
  form : K = diagonal (fun s => (background s : ℂ)) + (cores.map term).sum
  controlled : ∀ i ∈ cores, ControlledOn (mobile i) (window i) (term i)
  hermitian : ∀ i ∈ cores, (term i).IsHermitian
  separate : ∀ i ∈ cores, ∀ j ∈ cores, i ≠ j → Disjoint (mobile i) (window j)
  outside : ∀ i ∈ cores, ∀ s u, (∀ j ∉ mobile i, s j = u j) → background s = background u
  covered : ∀ i ∈ cores, ∃ I ∈ paid, window i ⊆ I

/-- The terminal rotation fixes the Pauli-z spin at each site outside its paid hulls. -/
def RepairFixesExterior {L : ℕ} (paid : Hulls L) (V : Frame L) : Prop :=
  ∀ i : Fin L, (∀ I ∈ paid, i ∉ I) → lbit V i 2 = siteOp i (pauli 2)

/-- Repair the grouped normal form with gates supported inside the paid hulls. -/
theorem TerminalDecomposition.repair_with_exterior {L : ℕ} {paid : Hulls L} {K : Op L}
    (d : TerminalDecomposition paid K) (geom : CoreGeometry paid 1) :
    K.IsHermitian ∧ ∃ V : Frame L, RepairLocal paid V ∧ RepairFixesExterior paid V ∧
      (inEigenbasis V K).IsDiag := by
  obtain ⟨g,supp,comm,D,diag,form⟩ := TerminalCoreRepair.settle d.cores d.nodup d.mobile
    d.window d.term (fun s => (d.background s : ℂ)) d.controlled d.hermitian d.separate
    (fun j hj s u h => congrArg Complex.ofReal (d.outside j hj s u h))
  have sums (S : List d.Index) (incl : ∀ j ∈ S, j ∈ d.cores) : (S.map d.term).sum.IsHermitian := by
    induction S with
    | nil => exact Matrix.isHermitian_zero
    | cons j js ih =>
      exact (d.hermitian j (incl j List.mem_cons_self)).add
        (ih (fun k hk => incl k (List.mem_cons_of_mem _ hk)))
  have fixed : RepairFixesExterior paid (d.cores.map g).prod := by
    intro i outside
    let Z := siteOp i (pauli 2)
    have product (S : List d.Index) (incl : ∀ j ∈ S, j ∈ d.cores) :
        Commute ((S.map g).prod : Op L) Z := by
      induction S with
      | nil => simp
      | cons j js ih =>
        have hj : j ∈ d.cores := incl j List.mem_cons_self
        obtain ⟨I,hI,sub⟩ := d.covered j hj
        have single : Commute (g j : Op L) Z :=
          ((supp j hj).support i (fun hi => outside I hI (sub hi)) (pauli 2)).symm
        simpa only [List.map_cons,List.prod_cons,Submonoid.coe_mul] using
          single.mul_left (ih (fun k hk => incl k (List.mem_cons_of_mem _ hk)))
    let V := (d.cores.map g).prod
    have h : Commute (V : Op L) Z := product _ fun _ hj => hj
    change star (V : Op L)*Z*(V : Op L) = Z
    rw [Matrix.mul_assoc,h.symm.eq,← Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul]
  constructor
  · rw [d.form]
    exact (Matrix.isHermitian_diagonal_of_self_adjoint _ (by funext s; simp)).add
      (sums _ fun _ h => h)
  · refine ⟨(d.cores.map g).prod,TerminalCoreRepair.lbit_supported_paid d.cores d.mobile d.window g
      supp comm paid geom.intervals d.covered,fixed,?_⟩
    have eq := (form (0 : Op L)).1
    simp only [add_zero,inEigenbasis,Matrix.mul_zero,Matrix.zero_mul] at eq
    have result := (congrArg (inEigenbasis (d.cores.map g).prod) d.form).trans eq
    exact result.symm ▸ diag

/-- Repair the grouped normal form while keeping the gates local to its paid hulls. -/
theorem TerminalDecomposition.repair {L : ℕ} {paid : Hulls L} {K : Op L}
    (d : TerminalDecomposition paid K) (geom : CoreGeometry paid 1) :
    K.IsHermitian ∧ ∃ V : Frame L, RepairLocal paid V ∧ (inEigenbasis V K).IsDiag := by
  obtain ⟨herm,V,loc,_,diag⟩ := d.repair_with_exterior geom
  exact ⟨herm,V,loc,diag⟩

/-- An attained logarithmic stopping scale with separated terminal cores
gives the full quasi-local approximate witness. There is no assumption
on their internal spacing, volume, or pending strength. -/
theorem stopped_qlaiom_of_separated_cores {P γ t} {p : Prices t} (ht : 0 < t)
    (stop : ℕ → ℕ) (x : ∀ L, ScaleClass P γ t p 0 L (stop L))
    (late : ∀ L, stoppingOrder p L ≤ stop L)
    (decompose : ∀ L, ∀ᵐ ω ∂law P, Nonempty (TerminalDecomposition ((x L).paid ω)
      (diagonal (fun s => ((x L).energy ω s : ℂ)) + ((x L).pending ω).total))) :
    IsQLAIOMLocalized (law P) (hamiltonian γ) := by
  let N (L : ℕ) (ω : ImbrieModel.Disorder) :=
    diagonal (fun s => ((x L).energy ω s : ℂ)) + ((x L).pending ω).total
  let good (L : ℕ) (ω : ImbrieModel.Disorder) (V : Frame L) :=
    RepairLocal ((x L).paid ω) V ∧ (inEigenbasis V (N L ω)).IsDiag
  let V (L : ℕ) (ω : ImbrieModel.Disorder) : Frame L :=
    if h : ∃ W, good L ω W then h.choose else 1
  have cert (L : ℕ) : ∀ᵐ ω ∂law P, (N L ω).IsHermitian ∧ good L ω (V L ω) := by
    filter_upwards [decompose L] with ω h
    obtain ⟨herm,found⟩ := h.some.repair ((x L).geometry ω)
    exact ⟨herm,by simpa only [V,dite_eq_left (show ∃ W, good L ω W from found)] using found.choose_spec⟩
  obtain ⟨κ,K,hκ,_,tails⟩ := terminal_repair_frame_law p ht
  let c := max 0 (p.strength 0)
  let error (L : ℕ) := (L:ℝ)*(c/(1+(L:ℝ))^2)
  let U (L : ℕ) (ω : ImbrieModel.Disorder) := V L ω * (x L).U ω
  have approx (L : ℕ) : ∀ᵐ ω ∂law P, ∃ D : Op L, D.IsDiag ∧
      ‖inEigenbasis (U L ω) (hamiltonian γ L ω) - D‖ ≤ error L := by
    filter_upwards [cert L,(x L).form,(x L).residual] with ω h form residual
    let R := ((x L).remainder ω).total
    change inEigenbasis ((x L).U ω) (hamiltonian γ L ω) = N L ω + R at form
    have rh : R.IsHermitian := by
      rw [show R = inEigenbasis ((x L).U ω) (hamiltonian γ L ω) - N L ω by rw [form]; abel]
      exact (isHermitian_inEigenbasis (boxHam_isHermitian γ ω 0 L)).sub h.1
    have bound := residual.2.unweighted (mul_nonneg (p.floor_pos.le.trans (p.floor_le _)) ht.le)
    obtain ⟨z,hz⟩ := BlockComparison.total_mod_scalar _ rh le_rfl bound
    let Z := (z:ℂ) • (1:Op L)
    have zdiag : Z.IsDiag := by
      intro s u ne
      simp [Z, Matrix.one_apply_ne ne]
    refine ⟨inEigenbasis (V L ω) (N L ω) + Z,h.2.2.add zdiag,?_⟩
    have comp : inEigenbasis (U L ω) (hamiltonian γ L ω) =
        inEigenbasis (V L ω) (inEigenbasis ((x L).U ω) (hamiltonian γ L ω)) := by
      simp [U,inEigenbasis,mul_assoc]
    have scalar : inEigenbasis (V L ω) Z = Z := by simp [inEigenbasis,Z]
    have eq : inEigenbasis (U L ω) (hamiltonian γ L ω) - (inEigenbasis (V L ω) (N L ω) + Z) =
        inEigenbasis (V L ω) (R-Z) := by
      rw [comp,form,inEigenbasis_sub,scalar]
      simp [inEigenbasis,Matrix.mul_add,Matrix.add_mul]
    rw [eq,norm_inEigenbasis]
    exact hz.trans (mul_le_mul_of_nonneg_left (strength_at_stop p ht (late L)) (Nat.cast_nonneg _))
  let D (L : ℕ) (ω : ImbrieModel.Disorder) := if h : ∃ Z : Op L, Z.IsDiag ∧
      ‖inEigenbasis (U L ω) (hamiltonian γ L ω)-Z‖ ≤ error L then h.choose else 0
  refine ⟨{ κ := κ, K := K, α := 1, κ_pos := hκ, α_pos := one_pos,
            U := U, D := D, ε := error, ε_tendsto := extensive_stop_decay c (le_max_left ..),
            diagonal := ?_, approx := ?_, tail_bound := ?_ }⟩
  · intro L ω
    dsimp only [D]
    split
    next h => exact h.choose_spec.1
    next => exact Matrix.isDiag_zero
  · intro L
    filter_upwards [approx L] with ω h
    simpa only [D,dite_eq_left h,MFI.opNorm_eq] using h.choose_spec.2
  · intro L i M pos
    exact tails (x L) (V L) ((cert L).mono fun _ h => h.2.1) i M pos

/-- It suffices to construct a physical run reaching the stopping order
with a separated normal form at its last scale. The terminal rotations
and their probability estimates are supplied by the preceding theorems. -/
theorem qaStatement_of_separated_terminal_runs (P : DisorderLaw)
    (runs : ∀ ν C : ℝ, 0 < ν → ∃ T > (0:ℝ), ∀ γ t : ℝ,
      T ≤ t → |γ| = Real.exp (-t) → LLA P γ ν C →
      ∃ (p : Prices t) (stop : ℕ → ℕ) (x : ∀ L, ScaleClass P γ t p 0 L (stop L)),
        (∀ L, stoppingOrder p L ≤ stop L) ∧
        ∀ L, ∀ᵐ ω ∂law P, Nonempty (TerminalDecomposition ((x L).paid ω)
          (diagonal (fun s => ((x L).energy ω s : ℂ)) + ((x L).pending ω).total))) :
    QAStatement P := by
  intro ν C hν
  obtain ⟨T,hT,run⟩ := runs ν C hν
  refine ⟨Real.exp (-T),Real.exp_pos _,?_⟩
  intro γ small lla
  by_cases zero : γ = 0
  · subst γ
    exact isQLAIOMLocalized_zero P
  have pos := abs_pos.mpr zero
  let t := -Real.log |γ|
  have le : T ≤ t := by
    have bound := Real.log_le_log pos small
    rw [Real.log_exp] at bound
    dsimp only [t]
    linarith
  have size : |γ| = Real.exp (-t) := by simp only [t,neg_neg,Real.exp_log pos]
  obtain ⟨p,stop,x,late,decompose⟩ := run γ t le size lla
  exact stopped_qlaiom_of_separated_cores (hT.trans_le le) stop x late decompose

end ImbrieModel.Multiscale
