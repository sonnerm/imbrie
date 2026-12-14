import imbrie.QAGaugeCarryTime

/-! # Exact evaluation of the total cost from the space-time register -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL Matrix PX PX.PW
namespace QAGauge.Track

variable {L : ℕ} {κ : Type} {T : QUNv.TwoRun L} {B : Chosen T} {G : Finset (Fin L)}
  {P : Params} {Z : GState L} {bs : List QUO2aRun.Trip}

def Entry.price (W ε us : ℝ) (φ : Fin L → ℝ) (a : Entry L) : ℝ :=
  QPS2.env W ε us a.weight a.grade 0 (QRS4C.sFloor φ a.sites)

def quote (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (a : Entry L) :=
  ∑ k ∈ S, Entry.price W ε us (φ k) a * dv k

theorem quote_pend (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ)
    (q : Z.st.pend.idx) : quote W ε us S φ dv (info Z (.inr q)) = waiting Z W ε us S φ dv q := by
  unfold quote waiting
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : QRS4C.sFloor (φ k) {(Z.st.pend.entry q).anchor} = φ k (Z.st.pend.entry q).anchor :=
    by simp [QRS4C.sFloor]
  simp only [Entry.price,info,h]

theorem seat_quote (P : Params) (Z : GState L) (R : PP.Reg) (bs : List QUO2aRun.Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (G : Finset (Fin L)) (b : I1OpStep.TIx L bs → Prop)
    (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (τ : I1OpStep.TIx L bs) :
    ∑ i ∈ seat P Z R bs t G b τ, quote W ε us S φ dv (info Z i) =
      if b τ then
        (∑ i ∈ assignedTo (QUO2aRun.stepDataT P Z R bs t) τ, contact G Z (incoming Z W ε us S φ dv) i) +
          ∑ q ∈ QFEcFrz.stockC P Z R bs t τ, waiting Z W ε us S φ dv q
      else 0 := by
  unfold seat
  split
  · rw [Finset.sum_disjSum,Finset.sum_filter]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun q _ => quote_pend W ε us S φ dv q)
  · exact Finset.sum_empty

theorem clock_quote (T : QUNv.TwoRun L) (B : Chosen T) (G : Finset (Fin L))
    (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) (j : ℕ) :
    contactCost T B G W ε us S φ dv j =
      ∑ i ∈ costNames T B G j, quote W ε us S φ dv (info (T.zA j) i) := by
  unfold costNames seats
  rw [Finset.sum_biUnion (seat_disjoint _ _ _ _ _ _ _)]
  exact Finset.sum_congr rfl fun τ _ => (seat_quote _ _ _ _ _ _ _ W ε us S φ dv τ).symm

def charges (T : QUNv.TwoRun L) (B : Chosen T) (G : Finset (Fin L)) (N : ℕ)
    (W ε us : ℝ) (φ : Fin L → ℝ) :=
  ∑ i ∈ costs T B G N, 2 * Entry.price W ε us φ (data T i)

theorem total_quote (T : QUNv.TwoRun L) (B : Chosen T) (G : Finset (Fin L)) (N : ℕ)
    (W ε us : ℝ) (S : Finset κ) (φ : κ → Fin L → ℝ) (dv : κ → ℝ) :
    2 * (∑ j ∈ Finset.range N, contactCost T B G W ε us S φ dv j) =
      ∑ k ∈ S, charges T B G N W ε us (φ k) * dv k := by
  have he : ∑ j ∈ Finset.range N, contactCost T B G W ε us S φ dv j =
      ∑ i ∈ costs T B G N, quote W ε us S φ dv (data T i) := by
    rw [costs,Finset.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => clock_quote T B G W ε us S φ dv j
  rw [he]
  unfold quote charges
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul,← Finset.mul_sum,mul_assoc]

end QAGauge.Track
