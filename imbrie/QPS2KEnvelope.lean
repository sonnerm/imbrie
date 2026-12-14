import imbrie.QPS2KData
import imbrie.I1RLDefs
import imbrie.I1OpStep
import imbrie.QUNearDef
import imbrie.QPS2Inv
import imbrie.QPS2IRun

/-! Output envelopes for the actual localized S2 coefficients. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Finset
namespace QPS2K
open MBL Matrix ImbrieModel PX PX.PW I1RLDefs I1OpStep QUNear QPS2

variable {L : ℕ} {Z : GState L} {P : Params} {bs : List QUO2aRun.Trip}
  (R' : PP.Reg) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
  (cn : TIx L bs → Bool) (D : Data Z bs)
  {W W' ε u Γ m : ℝ} {old : Finset QUO2aRun.Bix} {h : Fin bs.length → ℝ} {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ}
  {b : QUO2aRun.Bix}
  {ua : QUO2aRun.Bix → Z.st.aIdx → ℝ}
  {uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ}
  {up : QUO2aRun.Bix → Z.st.pend.idx → ℝ}

private theorem injection {α M : ℝ} {p : ℕ} {f : ℝ} (B : Finset (Fin bs.length))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (hD : D.Nonneg) (hResp : D.Response old ε u Pf b h m) (hM0 : 0 ≤ M)
    (hf : (∑ k ∈ B, D.rho b k) ≠ 0 → M ≤ |α| * Γ ^ p ∧
      (if b ∈ old then f ≤ (p : ℝ) + (Pf b : ℝ) else Pf b ≤ p ∧ f ≤ p)) :
    2 * M * (∑ k ∈ B, D.rho b k) ≤ env (2 * m) ε u α p (Pf b) f := by
  have hs0 : 0 ≤ ∑ k ∈ B, D.rho b k := sum_nonneg fun k _ => hD.2.2.2 b k
  have hs : (∑ k ∈ B, D.rho b k) ≤ D.mass b := by
    unfold Data.mass
    exact sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun k _ _ => hD.2.2.2 b k)
  by_cases hz : (∑ k ∈ B, D.rho b k) = 0
  · rw [hz, mul_zero]
    exact env_nonneg (mul_nonneg zero_le_two hResp.nonneg) hε.le _ _ _ _
  · obtain ⟨hM, hf⟩ := hf hz
    by_cases ho : b ∈ old
    · have hpos : f ≤ (p : ℝ) + (Pf b : ℝ) := by simpa [ho] using hf
      have hsum : (∑ k ∈ B, D.rho b k) ≤ m * ε ^ (u * (Pf b : ℝ)) :=
        hs.trans (by simpa [ho] using hResp.unweighted)
      have hΓp : Γ ^ p ≤ ε ^ (u * (p : ℝ)) := by
        rw [Real.rpow_mul hε.le, Real.rpow_natCast]
        exact pow_le_pow_left₀ hΓ0 hΓ p
      have hflo : ε ^ (u * (p : ℝ)) * ε ^ (u * (Pf b : ℝ)) ≤
          ε ^ (u * max (max (p : ℝ) (Pf b : ℝ)) f) := by
        rw [← Real.rpow_add hε]
        apply Real.rpow_le_rpow_of_exponent_ge hε hε1
        have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
        have hb0 : (0 : ℝ) ≤ Pf b := Nat.cast_nonneg _
        have hmax : max (max (p : ℝ) (Pf b : ℝ)) f ≤ (p : ℝ) + (Pf b : ℝ) := by
          exact max_le (max_le (by linarith) (by linarith)) hpos
        nlinarith
      have he0 : 0 ≤ ε ^ (u * (Pf b : ℝ)) := Real.rpow_nonneg hε.le _
      have hpow : Γ ^ p * ε ^ (u * (Pf b : ℝ)) ≤
          ε ^ (u * max (max (p : ℝ) (Pf b : ℝ)) f) :=
        (mul_le_mul_of_nonneg_right hΓp he0).trans hflo
      calc
        _ ≤ 2 * M * (m * ε ^ (u * (Pf b : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg zero_le_two hM0)
        _ ≤ 2 * (|α| * Γ ^ p) * (m * ε ^ (u * (Pf b : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM zero_le_two)
            (mul_nonneg hResp.nonneg he0)
        _ ≤ env (2 * m) ε u α p (Pf b) f := by
          unfold env
          have ht := mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg zero_le_two hResp.nonneg) (abs_nonneg α))
          nlinarith
    · have hfloor : Pf b ≤ p ∧ f ≤ p := by simpa [ho] using hf
      have hsum : (∑ k ∈ B, D.rho b k) ≤ m := hs.trans (by simpa [ho] using hResp.unweighted)
      have hi := inj_env hε hΓ0 hΓ (show (2 : ℝ) ≤ 2 by rfl) hM hfloor.1 hfloor.2
      calc
        _ ≤ env 2 ε u α p (Pf b) f * (∑ k ∈ B, D.rho b k) :=
          mul_le_mul_of_nonneg_right hi hs0
        _ ≤ env 2 ε u α p (Pf b) f * m :=
          mul_le_mul_of_nonneg_left hsum (env_nonneg zero_le_two hε.le _ _ _ _)
        _ = env (2 * m) ε u α p (Pf b) f := by unfold env; ring

private theorem combine {α x M : ℝ} {p : ℕ} {f : ℝ} (B : Finset (Fin bs.length))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (hD : D.Nonneg) (hResp : D.Response old ε u Pf b h m)
    (hWle : W + 2 * m ≤ W') (hM0 : 0 ≤ M)
    (hx : x ≤ env W ε u α p (Pf b) f)
    (hf : (∑ k ∈ B, D.rho b k) ≠ 0 → M ≤ |α| * Γ ^ p ∧
      (if b ∈ old then f ≤ (p : ℝ) + (Pf b : ℝ) else Pf b ≤ p ∧ f ≤ p)) :
    x + 2 * M * (∑ k ∈ B, D.rho b k) ≤ env W' ε u α p (Pf b) f := by
  calc
    _ ≤ env W ε u α p (Pf b) f + env (2 * m) ε u α p (Pf b) f :=
      add_le_add hx (injection D B hε hε1 hu hΓ0 hΓ hD hResp hM0 hf)
    _ = env (W + 2 * m) ε u α p (Pf b) f := by unfold env; ring
    _ ≤ _ := env_mono hWle hε.le _ _ _ _

theorem ord_envelope (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (hD : D.Nonneg) (hResp : D.Response old ε u Pf b h m) (hWle : W + 2 * m ≤ W')
    (hC : ColBounds Z W ε u Pf φ b (ua b) (uo b) (up b))
    (hF : Floors (P := P) R' t D Γ Pf φ old b)
    (i : (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.idx) :
    D.outO P R' t cn uo up b i ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).grade
        (Pf b) (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).anchor) := by
  rcases i with i | q
  · exact combine D (D.Bo i) hε hε1 hu hΓ0 hΓ hD hResp hWle (hD.1 i) (hC.oEnv i) (hF.ord i)
  · exact combine D (D.Bp q.1) hε hε1 hu hΓ0 hΓ hD hResp hWle (hD.2.1 q.1) (hC.pEnv q.1) (hF.pend q.1 q.2.1)

theorem pend_envelope (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u) (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u)
    (hD : D.Nonneg) (hResp : D.Response old ε u Pf b h m) (hWle : W + 2 * m ≤ W')
    (hC : ColBounds Z W ε u Pf φ b (ua b) (uo b) (up b))
    (hF : Floors (P := P) R' t D Γ Pf φ old b)
    (q : PSub (UL L) (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)) :
    D.outP P R' t cn up b q ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).grade
        (Pf b) (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).anchor) := by
  exact combine D (D.Bp q.1.1) hε hε1 hu hΓ0 hΓ hD hResp hWle (hD.2.1 q.1.1) (hC.pEnv q.1.1)
    (hF.pend q.1.1 q.1.2.1)

theorem atom_envelope (hε : 0 < ε) (hD : D.Nonneg)
    (hResp : D.Response old ε u Pf b h m) (hWle : W + 2 * m ≤ W')
    (hC : ColBounds Z W ε u Pf φ b (ua b) (uo b) (up b))
    (hSector : ∑ j, D.outA P R' t cn ua up b j ≤ W' * ε ^ (u * (Pf b : ℝ)))
    (j : (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.aIdx) :
    D.outA P R' t cn ua up b j ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).grade
        (Pf b) (aPhi φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j)) := by
  have hm0 : 0 ≤ m := hResp.nonneg
  have hWW : W ≤ W' := by linarith
  have hn : ∀ j, 0 ≤ D.outA P R' t cn ua up b j := by
    intro j
    rcases j with j | τ
    · exact hC.aNonneg j.1
    · exact tabLB_nonneg R' bs t cn hC.aNonneg hC.pNonneg D.S hD.2.2.1 D.Bt (hD.2.2.2 b) τ
  rcases j with j | τ
  · exact (hC.aEnv j.1).trans (env_mono hWW hε.le _ _ _ _)
  · have hsingle : D.outA P R' t cn ua up b (Sum.inr τ) ≤
        ∑ j, D.outA P R' t cn ua up b j :=
      single_le_sum (fun j _ => hn j) (mem_univ _)
    have hb : (0 : ℝ) ≤ (Pf b : ℝ) := Nat.cast_nonneg _
    have htotal := hsingle.trans hSector
    cases hc : cn τ <;>
      simpa [Data.outA, stA, QUO2aRun.outR, QUO2aRun.outStR, QUO2aRun.outAtom,
        PX.PW.GData.outSt, PX.StrongData.out, PX.Atom.weight, PX.Atom.grade,
        aPhi, aAnchor, env, hc, max_eq_right hb, max_eq_left hb] using htotal

end QPS2K
