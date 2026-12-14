import imbrie.QPS2JStep
import imbrie.I1OpStep

/-! # QPS2KData: primitive scalar inputs for the S2 step

This file fixes the inputs of QP_S2J_log section 8, item 1.  The output
coefficients remain exactly QPS2.stA/stO/stP.  No output envelope or output
sector is included among the hypotheses below.

`ColBounds` is the input invariant's nonnegative scalar part, with raw pending
indices.  `Reach` counts majorants seen by one birth, independently of the
column coefficients.  `Transfer` counts source weights, including multiplicity
in the assigned sets.  `Floors` applies only when the injection is nonzero.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QPS2K

open MBL Matrix PX PX.PW I1OpStep QPS2

variable {L : ℕ}

/-- The scalar data of the existing localized step. -/
structure Data (Z : GState L) (bs : List QUO2aRun.Trip) where
  Mo : Z.st.ord.idx → ℝ
  Bo : Z.st.ord.idx → Finset (Fin bs.length)
  Mp : Z.st.pend.idx → ℝ
  Bp : Z.st.pend.idx → Finset (Fin bs.length)
  Mt : TIx L bs → ℝ
  Bt : TIx L bs → Finset (Fin bs.length)
  S : TIx L bs → Finset Z.st.pend.idx
  rho : QUO2aRun.Bix → Fin bs.length → ℝ

namespace Data
variable {Z : GState L} {bs : List QUO2aRun.Trip} (D : Data Z bs)

def Nonneg : Prop :=
  (∀ i, 0 ≤ D.Mo i) ∧ (∀ q, 0 ≤ D.Mp q) ∧ (∀ τ, 0 ≤ D.Mt τ) ∧
    (∀ b i, 0 ≤ D.rho b i)

/-- The whole rotation response of one source column. -/
def mass (b : QUO2aRun.Bix) : ℝ := ∑ i, D.rho b i

/-- Source response weighted by the size of the birth it acts through. -/
def weightedMass (h : Fin bs.length → ℝ) (b : QUO2aRun.Bix) : ℝ :=
  ∑ i, D.rho b i * h i

/-- The primitive response inventory.  Old columns carry their source floor
in the response itself.  Fresh columns have only their own Kronecker source. -/
structure Response (old : Finset QUO2aRun.Bix) (ε u : ℝ) (Pf : QUO2aRun.Bix → ℕ)
    (b : QUO2aRun.Bix) (h : Fin bs.length → ℝ) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  unweighted : D.mass b ≤ if b ∈ old then m * ε ^ (u * (Pf b : ℝ)) else m
  weighted : D.weightedMass h b ≤ m * ε ^ (u * (Pf b : ℝ))

/-- Canonical tables have no injection. -/
def runMt (cn : TIx L bs → Bool) (τ : TIx L bs) : ℝ :=
  if cn τ = true then 0 else D.Mt τ

abbrev outA (P : Params) (R' : PP.Reg) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : TIx L bs → Bool) (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ)
    (up : QUO2aRun.Bix → Z.st.pend.idx → ℝ) :=
  stA (P := P) R' bs t cn ua up D.S D.Mt D.Bt D.rho

abbrev outO (P : Params) (R' : PP.Reg) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : TIx L bs → Bool) (uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ)
    (up : QUO2aRun.Bix → Z.st.pend.idx → ℝ) :=
  stO (P := P) R' bs t cn uo up D.Mo D.Bo D.Mp D.Bp D.rho

abbrev outP (P : Params) (R' : PP.Reg) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : TIx L bs → Bool) (up : QUO2aRun.Bix → Z.st.pend.idx → ℝ) :=
  stP (P := P) R' bs t cn up D.Mp D.Bp D.rho

end Data

/-- The scalar input bounds in a single column.  Its coefficient `W` may be
zero for a source which has not yet been read. -/
structure ColBounds (Z : GState L) (W ε u : ℝ) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin L → ℝ) (b : QUO2aRun.Bix)
    (ua : Z.st.aIdx → ℝ) (uo : Z.st.ord.idx → ℝ) (up : Z.st.pend.idx → ℝ) : Prop where
  aNonneg : ∀ j, 0 ≤ ua j
  oNonneg : ∀ i, 0 ≤ uo i
  pNonneg : ∀ q, 0 ≤ up q
  aEnv : ∀ j, ua j ≤ env W ε u (Z.st.atom j).weight (Z.st.atom j).grade (Pf b)
    (aPhi φ b (Z.st.atom j))
  oEnv : ∀ i, uo i ≤ env W ε u (Z.st.ord.entry i).weight (Z.st.ord.entry i).grade (Pf b)
    (φ b (Z.st.ord.entry i).anchor)
  pEnv : ∀ q, up q ≤ env W ε u (Z.st.pend.entry q).weight (Z.st.pend.entry q).grade (Pf b)
    (φ b (Z.st.pend.entry q).anchor)
  aSector : ∑ j, ua j ≤ W * ε ^ (u * (Pf b : ℝ))
  oSector : ∀ s : Finset Z.st.ord.idx, ∑ i ∈ s, uo i ≤ W * ε ^ (u * (Pf b : ℝ))
  pSector : ∀ s : Finset Z.st.pend.idx, ∑ q ∈ s, up q ≤ W * ε ^ (u * (Pf b : ℝ))

section Step
variable {Z : GState L} {P : Params} {bs : List QUO2aRun.Trip}
  (R' : PP.Reg) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool) (D : Data Z bs)

/-- Per-birth reach inventories.  These are sums of operator majorants, with
no sensitivity coefficients and no claimed output-sector inequalities.
Pending reach is needed only for unassigned records. -/
structure Reach (h : Fin bs.length → ℝ) (Rt Ro Rp : ℝ) : Prop where
  table : ∀ i, ∑ τ ∈ univ.filter (fun τ => i ∈ D.Bt τ), D.runMt cn τ ≤
    Rt * h i
  ord : ∀ (s : Finset Z.st.ord.idx) i,
    ∑ q ∈ s.filter (fun q => i ∈ D.Bo q), D.Mo q ≤ Ro * h i
  pend : ∀ (s : Finset Z.st.pend.idx),
    (∀ q ∈ s, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = none) → ∀ i,
    ∑ q ∈ s.filter (fun q => i ∈ D.Bp q), D.Mp q ≤ Rp * h i

/-- Weighted inventories of the source records which change kind.  The table
inventory is a double sum: the supersets `S τ` need not be disjoint. -/
structure Transfer (ε u : ℝ) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin L → ℝ) (b : QUO2aRun.Bix) (θA θO : ℝ) : Prop where
  assigned : ∑ τ, ∑ q ∈ D.S τ,
    |(Z.st.pend.entry q).weight| * ε ^
      (u * max (max ((Z.st.pend.entry q).grade : ℝ) (Pf b : ℝ))
        (φ b (Z.st.pend.entry q).anchor)) ≤ θA * ε ^ (u * (Pf b : ℝ))
  released : ∀ s : Finset (QUO2aRun.stepDataT P Z R' bs t).Rel,
    ∑ q ∈ s, |(Z.st.pend.entry q.1).weight| * ε ^
      (u * max (max ((Z.st.pend.entry q.1).grade : ℝ) (Pf b : ℝ))
        (φ b (Z.st.pend.entry q.1).anchor)) ≤ θO * ε ^ (u * (Pf b : ℝ))

/-- The injection-floor and majorant input.  Assigned pending records are not
given a high-grade assumption; they enter through `Transfer.assigned` instead.
Only fresh sources need grade at least `Pf b`.  Old sources carry that decay
in `Response`, leaving the weaker spatial condition `φ ≤ grade + Pf b`. -/
structure Floors (Γ : ℝ) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin L → ℝ) (old : Finset QUO2aRun.Bix) (b : QUO2aRun.Bix) : Prop where
  ord : ∀ i, (∑ k ∈ D.Bo i, D.rho b k) ≠ 0 →
    D.Mo i ≤ |(Z.st.ord.entry i).weight| * Γ ^ (Z.st.ord.entry i).grade ∧
    (if b ∈ old then
      φ b (Z.st.ord.entry i).anchor ≤ ((Z.st.ord.entry i).grade : ℝ) + (Pf b : ℝ)
    else Pf b ≤ (Z.st.ord.entry i).grade ∧
      φ b (Z.st.ord.entry i).anchor ≤ (Z.st.ord.entry i).grade)
  pend : ∀ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = none →
    (∑ k ∈ D.Bp q, D.rho b k) ≠ 0 →
    D.Mp q ≤ |(Z.st.pend.entry q).weight| * Γ ^ (Z.st.pend.entry q).grade ∧
    (if b ∈ old then
      φ b (Z.st.pend.entry q).anchor ≤ ((Z.st.pend.entry q).grade : ℝ) + (Pf b : ℝ)
    else Pf b ≤ (Z.st.pend.entry q).grade ∧
      φ b (Z.st.pend.entry q).anchor ≤ (Z.st.pend.entry q).grade)

/-- For the existing P5 choice `φ = 0`, no extra spatial premise is needed.
The grade floor is required only for fresh, nonzero injections. -/
theorem floors_zeroPhi (Γ : ℝ) (Pf : QUO2aRun.Bix → ℕ)
    (old : Finset QUO2aRun.Bix) (b : QUO2aRun.Bix)
    (hMo : ∀ i, D.Mo i ≤ |(Z.st.ord.entry i).weight| * Γ ^ (Z.st.ord.entry i).grade)
    (hMp : ∀ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = none →
      D.Mp q ≤ |(Z.st.pend.entry q).weight| * Γ ^ (Z.st.pend.entry q).grade)
    (ho : b ∉ old → ∀ i, (∑ k ∈ D.Bo i, D.rho b k) ≠ 0 → Pf b ≤ (Z.st.ord.entry i).grade)
    (hp : b ∉ old → ∀ q, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = none →
      (∑ k ∈ D.Bp q, D.rho b k) ≠ 0 → Pf b ≤ (Z.st.pend.entry q).grade) :
    Floors (P := P) R' t D Γ Pf (fun _ _ => 0) old b := by
  constructor
  · intro i hi
    refine ⟨hMo i, ?_⟩
    by_cases hb : b ∈ old
    · simp only [hb, ↓reduceIte]
      exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · simp only [hb, ↓reduceIte]
      exact ⟨ho hb i hi, Nat.cast_nonneg _⟩
  · intro q hq hi
    refine ⟨hMp q hq, ?_⟩
    by_cases hb : b ∈ old
    · simp only [hb, ↓reduceIte]
      exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · simp only [hb, ↓reduceIte]
      exact ⟨hp hb q hq hi, Nat.cast_nonneg _⟩

end Step
end QPS2K
