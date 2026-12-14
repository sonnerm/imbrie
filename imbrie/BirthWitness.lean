import imbrie.BirthInvariants
import imbrie.ext.bounded_mbl.LocalConjugation

/-! A geometric success, its complete transfer, and the earlier-diagonal prefix words. -/
noncomputable section
open MBL Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator
namespace ImbrieModel.Birth.Witness
open ImbrieModel.Birth.Geometry ImbrieModel.Birth.Records ImbrieModel.Birth.Stage

/-- On the one-site volume a single eligible wait really does get through the scan. -/
theorem oneSite_candidate :
    let C : Waiting := ⟨Ival.point 0, 100⟩
    IsCandidate Geo.witness 100 0 1 (single C) C (Ival.point 0) := by
  intro C
  refine ⟨by simp [ImbrieModel.Birth.Geometry.single], by norm_num [Eligible, Waiting.mass, C, Ival.point, Ival.len], Ival.point 0, ?_, ?_⟩
  · intro z
    constructor
    · intro hz
      change 0 ≤ z ∧ z ≤ 0 at hz
      have eq : z = 0 := le_antisymm hz.2 hz.1
      subst z
      exact ⟨by decide, by decide, by simp [C, qdist, Ival.point, Ival.hi]⟩
    · rintro ⟨lo, hi, -⟩
      have eq : z = 0 := by omega
      subst z
      exact ⟨le_rfl, le_rfl⟩
  · apply AttemptFrom.done
    · rintro W ⟨mem, ne, -⟩
      exact ne (Finset.mem_singleton.mp mem)
    · change ¬ (25 : ℝ) * 100 < cellCount ∅ (Ival.point 0)
      rw [Invariants.cellCount_empty]
      norm_num [Ival.point, Ival.len]
    · rintro W ⟨mem, ne, -⟩
      exact ne (Finset.mem_singleton.mp mem)
    · rintro P ⟨mem, -⟩
      exact Finset.notMem_empty P mem


abbrev site := Ival.point 0
abbrev waiting : Waiting := ⟨site, 100⟩
abbrev geo := single waiting
abbrev inputs (γ : ℝ) (ω : Disorder) := initial γ 0 1 (fun _ => false) ω
abbrev assigned (γ : ℝ) (ω : Disorder) :=
  assignedFamily (inputs γ ω) site site (Constants.witness.sched.L 1)

def block (γ : ℝ) (ω : Disorder) : Block 1 where
  core := ⟨site, site, 100⟩
  base := site
  cmp := site
  box := site
  anchor := 0
  clock := ⟨(0 : ℕ), .commit, 0⟩
  assigned := assigned γ ω
  ctx := 1
  d := 2
  p := 2
  cond := fun v _ => ((assigned γ ω).total v).submatrix
    (fun b _ => b) (fun b _ => b)

private theorem onlyCandidate (C : Waiting) (B : Ival) :
    IsCandidate Geo.witness 100 0 1 geo C B ↔ C = waiting ∧ B = site := by
  constructor
  · rintro ⟨mem, _, Q, collar, trace⟩
    obtain rfl := Finset.mem_singleton.mp mem
    have eq : Q = site := by
      apply Ival.le_antisymm'
      · have lo := (collar Q.lo).mp (show Q.Mem Q.lo by simp [Ival.Mem, Ival.hi])
        have hi := (collar Q.hi).mp (show Q.Mem Q.hi by simp [Ival.Mem, Ival.hi])
        have hh : Q.hi < 0 + (1 : ℤ) := hi.2.1
        exact ⟨lo.1, by change Q.hi ≤ 0; omega⟩
      · have h := (collar 0).mpr (show InCollar geo.guards 0 1 site _ 0 from
            ⟨by decide, by decide, by simp [qdist, site, Ival.point, Ival.hi]⟩)
        exact ⟨h.1, h.2⟩
    cases trace with
    | absorb _ _ _ h _ => exact False.elim (Finset.notMem_empty _ h.1.1)
    | done => exact ⟨rfl, eq⟩
  · rintro ⟨rfl, rfl⟩
    exact oneSite_candidate

theorem roster (γ : ℝ) (ω : Disorder) :
    CandidateRoster Constants.witness 0 1 0 geo [block γ ω] {(waiting, site, site)} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C B
    change IsCandidate Geo.witness (Schedule.witness.L 0) 0 1 geo C B ↔ _
    rw [Schedule.witness_L_zero, onlyCandidate]
    simp
  · intro x hx y hy _
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact ⟨block γ ω, by simp, rfl, rfl, rfl⟩
  · intro nb hn
    obtain rfl := List.mem_singleton.mp hn
    exact ⟨waiting, ⟨by simp [block], rfl⟩, fun C h => by simpa [block] using h.1⟩

private theorem assignedSupport (γ : ℝ) (ω : Disorder) (i : (assigned γ ω).ι) :
    ((assigned γ ω).get i).supp.ival = site ∧ ((assigned γ ω).get i).box = site := by
  rcases i with ((i | j) | k) | l
  · rcases i with ⟨(i | j), _⟩
    · change Fin 1 at i
      fin_cases i
      exact ⟨rfl, rfl⟩
    · change Fin 2 at j
      fin_cases j <;> exact ⟨rfl, rfl⟩
  · exact j.1.elim
  · exact Fin.elim0 k.1.1
  · rcases l with ⟨⟨⟨i, _⟩, _⟩, ⟨u, _⟩⟩
    fin_cases i
    exact ⟨rfl, rfl⟩

private theorem hullSite {p : Ival → Prop} (h : p site) (hs : ∀ I, p I → I = site) :
    IsHullOf p site :=
  ⟨fun I hi => (hs I hi) ▸ Ival.le_rfl' site, fun _ hj => hj site h⟩

theorem blockOK (γ : ℝ) (ω : Disorder) :
    BlockOK Constants.witness 0 0 (Constants.witness.sched.L 0)
      (Constants.witness.sched.L 1) (inputs γ ω) geo (block γ ω) := by
  constructor
  · exact Schedule.witness_L_zero.symm
  · rfl
  · rfl
  · refine ⟨site, hullSite (Or.inl rfl) ?_, isSaturation_empty _⟩
    rintro I (h | ⟨i, rfl⟩ | ⟨j, _⟩)
    · exact h
    · exact (assignedSupport γ ω i).1
    · exact Fin.elim0 j.1
  · change site = Ival.clip 0 1 (site.pad _)
    simp [Ival.clip, Ival.pad, site, Ival.point, Ival.hi, Ival.ofEnds]
    omega
  · rintro ⟨x, _, hx⟩
    contradiction
  · apply hullSite (Or.inl rfl)
    rintro I (h | h | ⟨i, rfl⟩)
    · exact h
    · exact h
    · exact (assignedSupport γ ω i).2

theorem singleCommit (γ : ℝ) (ω : Disorder) :
    ∃ s' : State 1, Commit Constants.witness 0 0 (inputs γ ω) geo s' ∧
      s'.ref.blocks = [block γ ω] := by
  refine ⟨{ inputs γ ω with
             ref := _
             regular := _
             pending := _
             geo := commitGeo geo _ {(waiting, site, site)}
             births := _
             clock := _ },
    ⟨[block γ ω], {(waiting, site, site)}, roster γ ω, by simp, ?_,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  intro nb h
  obtain rfl := List.mem_singleton.mp h
  exact blockOK γ ω

/-- The one-spin grade-two diagonal and grade-three transverse term in the bare basis. -/
theorem spinCoefficients (v : ℂ) :
    let X := pauli 0
    let Z := pauli 2
    let J := Z * X
    let A₁ := (v / 2) • J
    let W := v • X
    let D₂ := (1/2 : ℂ) • (A₁*W-W*A₁)
    let W₃ := (1/3 : ℂ) • (A₁*(A₁*W-W*A₁)-(A₁*W-W*A₁)*A₁)
    D₂ = (v^2/2) • Z ∧ W₃ = (-v^3/3) • X ∧
      Z*((-v^3/6) • J)-((-v^3/6) • J)*Z = W₃ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The first restored commutator has degree five. -/
theorem restoredCoefficient (v : ℂ) :
    let Z := pauli 2
    let X := pauli 0
    let A := (-v^3/6) • (Z*X)
    let D := (v^2/2) • Z
    A*D-D*A = (v^5/6) • X := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

open BoundedMBL.Interaction in
/-- The unchanged grade-two atom and the positive-length old words give its exact
rotation by the degree-three generator, with the full factorial tail. -/
theorem spinPrefixTransport (v : ℂ) :
    let Z := siteOp (0 : Fin 1) (pauli 2)
    let X := siteOp (0 : Fin 1) (pauli 0)
    let A := (-v^3/6) • (Z*X)
    let D := (v^2/2) • Z
    D + (∑' k : ℕ, ((k+1).factorial : ℂ)⁻¹ • ((ad A^(k+1)) D)) =
      exp A * D * exp (-A) := by
  intro Z X A D
  have hs := hasSum_ad A D
  have h := hs.summable.sum_add_tsum_nat_add 1
  rw [hs.tsum_eq] at h
  simpa using h

end ImbrieModel.Birth.Witness
