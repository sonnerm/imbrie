import imbrie.QPS2KData
import imbrie.QPS2JSector
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.QUNearDef

/-! Sector estimates for the explicit step coefficients. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators Classical
open Finset
namespace QPS2K
open MBL Matrix ImbrieModel PX PX.PW I1RLDefs I1OpStep QUNear QPS2
variable {L : ℕ} {Z : GState L} {P : Params} {bs : List QUO2aRun.Trip}
variable (R' : PP.Reg) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool) (D : Data Z bs)
variable (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ) (uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ)
  (up : QUO2aRun.Bix → Z.st.pend.idx → ℝ)
variable {W ε u : ℝ} {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
  {b : QUO2aRun.Bix} {Rt Ro Rp θA θO : ℝ} {h : Fin bs.length → ℝ}
variable (hW : 0 ≤ W) (hε : 0 ≤ ε) (hD : D.Nonneg)
  (hC : ColBounds Z W ε u Pf φ b (ua b) (uo b) (up b))
  (hR : Reach (P := P) R' t cn D h Rt Ro Rp)
  (hT : W = 0 ∨ Transfer (P := P) R' t D ε u Pf φ b θA θO)

/-- A record inventory with a birth-dependent weight. -/
theorem step_sector_weighted {α : Type*} {n : ℕ} (s : Finset α)
    (M : α → ℝ) (B : α → Finset (Fin n)) (ρ h : Fin n → ℝ)
    (hρ : ∀ k, 0 ≤ ρ k) {R : ℝ}
    (hR : ∀ k, ∑ q ∈ s.filter (fun q => k ∈ B q), M q ≤ R * h k) :
    ∑ q ∈ s, 2 * M q * ∑ k ∈ B q, ρ k ≤
      2 * R * ∑ k, ρ k * h k := by
  have heq := step_sector s (fun _ => 0) M B ρ
  simp only [zero_add, Finset.sum_const_zero] at heq
  rw [heq]
  have hb : (∑ k, ρ k * ∑ q ∈ s.filter (fun q => k ∈ B q), M q) ≤
      R * ∑ k, ρ k * h k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    calc
      ρ k * ∑ q ∈ s.filter (fun q => k ∈ B q), M q ≤ ρ k * (R * h k) :=
        mul_le_mul_of_nonneg_left (hR k) (hρ k)
      _ = R * (ρ k * h k) := by ring
  linarith

include ua uo up hW hε hD hC hR hT in
theorem atom_sector :
    ∑ x, D.outA P R' t cn ua up b x ≤
      W * (1 + θA) * ε ^ (u * (Pf b : ℝ)) + 2 * Rt * D.weightedMass h b := by
  let E := ε ^ (u * (Pf b : ℝ))
  have htr : (∑ τ, ∑ q ∈ D.S τ, up b q) ≤ θA * (W * E) := by
    rcases hT with hz | hT
    · subst W
      simp only [zero_mul, mul_zero]
      apply Finset.sum_nonpos
      intro τ _
      apply Finset.sum_nonpos
      intro q _
      simpa [env] using hC.pEnv q
    · calc
        _ ≤ ∑ τ, ∑ q ∈ D.S τ, W * (|(Z.st.pend.entry q).weight| * ε ^
            (u * max (max ((Z.st.pend.entry q).grade : ℝ) (Pf b : ℝ))
              (φ b (Z.st.pend.entry q).anchor))) := by
          apply Finset.sum_le_sum
          intro τ _
          apply Finset.sum_le_sum
          intro q _
          simpa [env, mul_assoc] using hC.pEnv q
        _ = W * ∑ τ, ∑ q ∈ D.S τ, |(Z.st.pend.entry q).weight| * ε ^
            (u * max (max ((Z.st.pend.entry q).grade : ℝ) (Pf b : ℝ))
              (φ b (Z.st.pend.entry q).anchor)) := by
          simp only [Finset.mul_sum]
        _ ≤ W * (θA * E) := mul_le_mul_of_nonneg_left hT.assigned hW
        _ = θA * (W * E) := by ring
  have hreach : ∑ τ, (2 * D.runMt cn τ * ∑ k ∈ D.Bt τ, D.rho b k) ≤
      2 * Rt * D.weightedMass h b := by
    have hb := step_sector_weighted (univ : Finset (TIx L bs)) (D.runMt cn) D.Bt
      (D.rho b) h (hD.2.2.2 b) (fun k => hR.table k)
    simpa [Data.weightedMass] using hb
  rw [step_atom_sector]
  have heq : (∑ τ, (∑ q ∈ D.S τ, up b q +
      if cn τ = true then 0 else 2 * D.Mt τ * ∑ k ∈ D.Bt τ, D.rho b k)) =
      (∑ τ, ∑ q ∈ D.S τ, up b q) +
        ∑ τ, 2 * D.runMt cn τ * ∑ k ∈ D.Bt τ, D.rho b k := by
    rw [Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro τ _
    by_cases hc : cn τ = true <;> simp [Data.runMt, hc]
  rw [heq]
  change _ ≤ W * (1 + θA) * E + 2 * Rt * D.weightedMass h b
  have ha := hC.aSector
  change _ ≤ W * E at ha
  nlinarith

/-- Pull an injection sum back along an injective record map. -/
theorem injection_image {α β : Type*} {n : ℕ} (s : Finset α) (f : α → β)
    (hf : Function.Injective f) (M : β → ℝ) (B : β → Finset (Fin n))
    (ρ h : Fin n → ℝ) (hρ : ∀ k, 0 ≤ ρ k) {R : ℝ}
    (hreach : ∀ k, ∑ q ∈ (s.image f).filter (fun q => k ∈ B q), M q ≤ R * h k) :
    ∑ q ∈ s, 2 * M (f q) * ∑ k ∈ B (f q), ρ k ≤ 2 * R * ∑ k, ρ k * h k := by
  have hb := step_sector_weighted (s.image f) M B ρ h hρ hreach
  simpa only [Finset.sum_image hf.injOn] using hb

include ua uo up hW hε hD hC hR hT in
theorem ord_sector (s : Finset (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.idx) :
    ∑ x ∈ s, D.outO P R' t cn uo up b x ≤
      W * (1 + θO) * ε ^ (u * (Pf b : ℝ)) + 2 * (Ro + Rp) * D.weightedMass h b := by
  let E := ε ^ (u * (Pf b : ℝ))
  let l := s.toLeft
  let r := s.toRight
  have hi₁ : (∑ i ∈ l, 2 * D.Mo i * ∑ k ∈ D.Bo i, D.rho b k) ≤
      2 * Ro * D.weightedMass h b := by
    have h := injection_image l id Function.injective_id D.Mo D.Bo (D.rho b) h
      (hD.2.2.2 b) (fun k => by simpa using hR.ord l k)
    simpa [Data.weightedMass] using h
  have hi₂ : (∑ q ∈ r, 2 * D.Mp q.1 * ∑ k ∈ D.Bp q.1, D.rho b k) ≤
      2 * Rp * D.weightedMass h b := by
    have ha : ∀ q ∈ r.image (fun q => q.1),
        (QUO2aRun.stepDataT P Z R' bs t).asgQ q = none := by
      intro q hq
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hq
      exact q.2.1
    have h := injection_image r (fun q => q.1) Subtype.val_injective D.Mp D.Bp (D.rho b) h
      (hD.2.2.2 b) (hR.pend _ ha)
    simpa [Data.weightedMass] using h
  have ht : (∑ q ∈ r, up b q.1) ≤ θO * (W * E) := by
    rcases hT with hz | hT
    · subst W
      simp only [zero_mul, mul_zero]
      apply Finset.sum_nonpos
      intro q _
      simpa [env] using hC.pEnv q.1
    · exact transfer_of_env r (fun q => up b q.1) (fun q => (Z.st.pend.entry q.1).weight)
        (fun q => (Z.st.pend.entry q.1).grade) (fun q => φ b (Z.st.pend.entry q.1).anchor)
        hW (fun q _ => hC.pEnv q.1) (hT.released r)
  have ho := hC.oSector l
  change _ ≤ W * E at ho
  have heq : (∑ x ∈ s, D.outO P R' t cn uo up b x) =
      (∑ i ∈ l, uo b i) + (∑ i ∈ l, 2 * D.Mo i * ∑ k ∈ D.Bo i, D.rho b k) +
      ((∑ q ∈ r, up b q.1) + (∑ q ∈ r, 2 * D.Mp q.1 * ∑ k ∈ D.Bp q.1, D.rho b k)) := by
    exact (Finset.sum_sum_eq_sum_toLeft_add_sum_toRight s _).trans
      (by simp only [l, r, Data.outO, stO, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib])
  rw [heq]
  change _ ≤ W * (1 + θO) * E + 2 * (Ro + Rp) * D.weightedMass h b
  nlinarith

include ua uo up hW hε hD hC hR hT in
theorem pend_sector (s : Finset (PSub (UL L) (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn))) :
    ∑ x ∈ s, D.outP P R' t cn up b x ≤
      W * ε ^ (u * (Pf b : ℝ)) + 2 * Rp * D.weightedMass h b := by
  let E := ε ^ (u * (Pf b : ℝ))
  let f := fun (q : PSub (UL L) (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)) => q.1.1
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact Subtype.ext h
  have ha : ∀ q ∈ s.image f, (QUO2aRun.stepDataT P Z R' bs t).asgQ q = none := by
    intro q hq
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hq
    exact q.1.2.1
  have hi : (∑ q ∈ s, 2 * D.Mp (f q) * ∑ k ∈ D.Bp (f q), D.rho b k) ≤
      2 * Rp * D.weightedMass h b := by
    have h := injection_image s f hf D.Mp D.Bp (D.rho b) h (hD.2.2.2 b) (hR.pend _ ha)
    simpa [Data.weightedMass] using h
  have hp : (∑ q ∈ s, up b (f q)) ≤ W * E := by
    have h := hC.pSector (s.image f)
    simpa only [Finset.sum_image hf.injOn] using h
  simp only [Data.outP, stP, Finset.sum_add_distrib]
  change _ ≤ W * E + 2 * Rp * D.weightedMass h b
  nlinarith

end QPS2K
