import imbrie.I1OpStep
import imbrie.I1RLDefs
import imbrie.QFGeoPK
import imbrie.QPS2IRun
import imbrie.QPS2Inv
import imbrie.QPS2KBudget
import imbrie.QPS2KData
import imbrie.QPS2KSector
import imbrie.QUNearDef

/-! # QFGeoPKStep · `QPS2K.step_bounds` at the series coefficient `stAT`

QA workflow, geo, round 2, worker `geo-r2-pk`. Log: `imbrie/QF_GEO_PK_log.md`. New file; no existing file edited.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QFGeoPKStep

open MBL Matrix PX PX.PW I1RLDefs I1OpStep QUNear QPS2 QPS2K

variable {L : ℕ} {Z : GState L} {P : Params} {bs : List QUO2aRun.Trip}
  (R' : PP.Reg) (t : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool)

/-- **The atom sector of a column after the step, series form** (exact). -/
theorem step_atom_sector_T (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ)
    (upU : QUO2aRun.Bix → Z.st.pend.idx → ℝ) (Mt : TIx L bs → ℝ)
    (Bt : TIx L bs → Finset (Fin bs.length)) (ρ : QUO2aRun.Bix → Fin bs.length → ℝ)
    (b : QUO2aRun.Bix) :
    ∑ x, QFGeoS2TDef.stAT P Z R' bs t cn ua upU Mt Bt ρ b x =
      ∑ j, ua b j + ∑ τ : TIx L bs, ((∑' q, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
          then upU b q else 0) +
        (if cn τ = true then 0 else 2 * Mt τ * ∑ k ∈ Bt τ, ρ b k)) := by
  have hsum : ∑ x, QFGeoS2TDef.stAT P Z R' bs t cn ua upU Mt Bt ρ b x =
      ∑ j : {j // (QUO2aRun.stepDataT P Z R' bs t).asgA j = none}, ua b j.1 +
        ∑ τ, QFGeoS2TDef.tabLBT P Z R' bs t cn (ua b) (upU b) Mt Bt (ρ b) τ :=
    Fintype.sum_sum_type _
  have hpart : ∑ j, ua b j =
      ∑ j : {j // (QUO2aRun.stepDataT P Z R' bs t).asgA j = none}, ua b j.1 +
      ∑ τ, ∑ j ∈ univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ), ua b j :=
    QPS2.sum_atoms_asg (QUO2aRun.stepDataT P Z R' bs t).asgA (ua b)
  rw [hsum, hpart, add_assoc]
  congr 1
  refine Eq.trans ?_ Finset.sum_add_distrib
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold QFGeoS2TDef.tabLBT QFGeoS2TDef.asgBT
  have e : ∑ j, (if (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ then ua b j else 0) =
      ∑ j ∈ univ.filter (fun j => (QUO2aRun.stepDataT P Z R' bs t).asgA j = some τ), ua b j :=
    (Finset.sum_filter _ _).symm
  rw [e, add_assoc]
  congr!

theorem stAT_nonneg (D : Data Z bs) (hD : D.Nonneg) {ua : Z.st.aIdx → ℝ} {up : Z.st.pend.idx → ℝ}
    (hua : ∀ j, 0 ≤ ua j) (hup : ∀ q, 0 ≤ up q) (b : QUO2aRun.Bix) (τ : TIx L bs) :
    0 ≤ QFGeoS2TDef.tabLBT P Z R' bs t cn ua up D.Mt D.Bt (D.rho b) τ := by
  unfold QFGeoS2TDef.tabLBT QFGeoS2TDef.asgBT
  refine add_nonneg (add_nonneg (Finset.sum_nonneg fun j _ => ?_) (tsum_nonneg fun q => ?_)) ?_
  · split_ifs
    · exact hua j
    · exact le_rfl
  · split_ifs
    · exact hup q
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg zero_le_two (hD.2.2.1 τ))
        (Finset.sum_nonneg fun k _ => hD.2.2.2 b k)

/-- **The atom sector bound, series form** (`QPS2K.atom_sector` at `stAT`). -/
theorem atom_sector_T {W ε u Rt Ro Rp θA θO : ℝ} {Pf : QUO2aRun.Bix → ℕ}
    {φ : QUO2aRun.Bix → Fin L → ℝ} {b : QUO2aRun.Bix} {h : Fin bs.length → ℝ}
    (D : Data Z bs) (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ) (uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ)
    (up : QUO2aRun.Bix → Z.st.pend.idx → ℝ) (hW : 0 ≤ W) (hD : D.Nonneg)
    (hC : ColBounds Z W ε u Pf φ b (ua b) (uo b) (up b))
    (hR : Reach (P := P) R' t cn D h Rt Ro Rp)
    (hT : W = 0 ∨ QFGeoS2TDef.TransferT (Z := Z) (P := P) (bs := bs) R' t ε u Pf φ b θA θO) :
    ∑ x, QFGeoS2TDef.stAT P Z R' bs t cn ua up D.Mt D.Bt D.rho b x ≤
      W * (1 + θA) * ε ^ (u * (Pf b : ℝ)) + 2 * Rt * D.weightedMass h b := by
  let E := ε ^ (u * (Pf b : ℝ))
  have htr := (QFGeoPK.asg_series_le (P := P) R' t hW (up b) hC.pNonneg hC.pEnv hT).2
  have hreach : ∑ τ, (2 * D.runMt cn τ * ∑ k ∈ D.Bt τ, D.rho b k) ≤
      2 * Rt * D.weightedMass h b := by
    have hb := step_sector_weighted (univ : Finset (TIx L bs)) (D.runMt cn) D.Bt
      (D.rho b) h (hD.2.2.2 b) (fun k => hR.table k)
    simpa [Data.weightedMass] using hb
  rw [step_atom_sector_T]
  have heq : (∑ τ : TIx L bs, ((∑' q, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
          then up b q else 0) +
      if cn τ = true then 0 else 2 * D.Mt τ * ∑ k ∈ D.Bt τ, D.rho b k)) =
      (∑ τ : TIx L bs, ∑' q, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ then up b q else 0) +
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
  have htr' : (∑ τ : TIx L bs, ∑' q, if (QUO2aRun.stepDataT P Z R' bs t).asgQ q = some τ
      then up b q else 0) ≤ θA * (W * E) := htr
  nlinarith

/-- **The atom envelope, series form** (`QPS2K.atom_envelope` at `stAT`). -/
theorem atom_envelope_T {W W' ε u m : ℝ} {old : Finset QUO2aRun.Bix} {h : Fin bs.length → ℝ}
    {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ} {b : QUO2aRun.Bix}
    (D : Data Z bs) {ua : QUO2aRun.Bix → Z.st.aIdx → ℝ}
    {uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ} {up : QUO2aRun.Bix → Z.st.pend.idx → ℝ}
    (hε : 0 < ε) (hD : D.Nonneg)
    (hResp : D.Response old ε u Pf b h m) (hWle : W + 2 * m ≤ W')
    (hC : ColBounds Z W ε u Pf φ b (ua b) (uo b) (up b))
    (hSector : ∑ j, QFGeoS2TDef.stAT P Z R' bs t cn ua up D.Mt D.Bt D.rho b j ≤
      W' * ε ^ (u * (Pf b : ℝ)))
    (j : (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.aIdx) :
    QFGeoS2TDef.stAT P Z R' bs t cn ua up D.Mt D.Bt D.rho b j ≤
      env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).weight
        ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).grade
        (Pf b) (aPhi φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j)) := by
  have hm0 : 0 ≤ m := hResp.nonneg
  have hWW : W ≤ W' := by linarith
  have hn : ∀ j, 0 ≤ QFGeoS2TDef.stAT P Z R' bs t cn ua up D.Mt D.Bt D.rho b j := by
    intro j
    rcases j with j | τ
    · exact hC.aNonneg j.1
    · exact stAT_nonneg R' t cn D hD hC.aNonneg hC.pNonneg b τ
  rcases j with j | τ
  · exact (hC.aEnv j.1).trans (env_mono hWW hε.le _ _ _ _)
  · have hsingle : QFGeoS2TDef.stAT P Z R' bs t cn ua up D.Mt D.Bt D.rho b (Sum.inr τ) ≤
        ∑ j, QFGeoS2TDef.stAT P Z R' bs t cn ua up D.Mt D.Bt D.rho b j :=
      single_le_sum (fun j _ => hn j) (mem_univ _)
    have hb : (0 : ℝ) ≤ (Pf b : ℝ) := Nat.cast_nonneg _
    have htotal := hsingle.trans hSector
    cases hc : cn τ <;>
      simpa [QFGeoS2TDef.stAT, QUO2aRun.outR, QUO2aRun.outStR, QUO2aRun.outAtom,
        PX.PW.GData.outSt, PX.StrongData.out, PX.Atom.weight, PX.Atom.grade,
        aPhi, aAnchor, env, hc, max_eq_right hb, max_eq_left hb] using htotal

/-- **The six output clauses of one column, series form for the atoms** (`QPS2K.OutputBounds` with
`D.outA` replaced by `stAT`; the clauses on the ordinary and pending coefficients are unchanged). -/
structure OutputBoundsT (D : Data Z bs) (W' ε u : ℝ) (Pf : QUO2aRun.Bix → ℕ)
    (φ : QUO2aRun.Bix → Fin L → ℝ) (b : QUO2aRun.Bix)
    (ua : QUO2aRun.Bix → Z.st.aIdx → ℝ) (uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ)
    (up : QUO2aRun.Bix → Z.st.pend.idx → ℝ) : Prop where
  aEnv : ∀ j, QFGeoS2TDef.stAT P Z R' bs t cn ua up D.Mt D.Bt D.rho b j ≤
    env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).weight
      ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j).grade (Pf b)
      (aPhi φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.atom j))
  oEnv : ∀ i, D.outO P R' t cn uo up b i ≤
    env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).weight
      ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).grade (Pf b)
      (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.entry i).anchor)
  pEnv : ∀ q, D.outP P R' t cn up b q ≤
    env W' ε u ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).weight
      ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).grade (Pf b)
      (φ b ((QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.pend.entry q.1).anchor)
  aSector : ∑ j, QFGeoS2TDef.stAT P Z R' bs t cn ua up D.Mt D.Bt D.rho b j ≤
    W' * ε ^ (u * (Pf b : ℝ))
  oSector : ∀ s : Finset (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn).st.ord.idx,
    ∑ i ∈ s, D.outO P R' t cn uo up b i ≤ W' * ε ^ (u * (Pf b : ℝ))
  pSector : ∀ s : Finset (PSub (UL L) (QUO2aRun.outR (QUO2aRun.stepDataT P Z R' bs t) cn)),
    ∑ q ∈ s, D.outP P R' t cn up b q ≤ W' * ε ^ (u * (Pf b : ℝ))

/-- **`QPS2K.step_bounds` at the series coefficient** (HEADLINE). -/
theorem step_bounds_T (D : Data Z bs) {V W' ε u Γ Rt Ro Rp θA θO m : ℝ}
    {Pf : QUO2aRun.Bix → ℕ} {φ : QUO2aRun.Bix → Fin L → ℝ} {b : QUO2aRun.Bix}
    {old : Finset QUO2aRun.Bix} {weights : Fin bs.length → ℝ}
    {ua : QUO2aRun.Bix → Z.st.aIdx → ℝ} {uo : QUO2aRun.Bix → Z.st.ord.idx → ℝ}
    {up : QUO2aRun.Bix → Z.st.pend.idx → ℝ}
    (hV : 0 ≤ V) (hε : 0 < ε) (hε1 : ε ≤ 1) (hu : 0 ≤ u)
    (hΓ0 : 0 ≤ Γ) (hΓ : Γ ≤ ε ^ u) (hD : D.Nonneg)
    (hRt : 0 ≤ Rt) (hRo : 0 ≤ Ro) (hRp : 0 ≤ Rp)
    (hC : ColBounds Z V ε u Pf φ b (ua b) (uo b) (up b))
    (hF : Floors (P := P) R' t D Γ Pf φ old b)
    (hR : Reach (P := P) R' t cn D weights Rt Ro Rp)
    (hT : V = 0 ∨ QFGeoS2TDef.TransferT (Z := Z) (P := P) (bs := bs) R' t ε u Pf φ b θA θO)
    (hResp : D.Response old ε u Pf b weights m)
    (hB : Budget V W' Rt Ro Rp θA θO m) :
    OutputBoundsT (P := P) R' t cn D W' ε u Pf φ b ua uo up := by
  -- the four clauses that do not read the finite cover: `QPS2K.step_bounds` at `S := ∅`
  let D' : Data Z bs := { D with S := fun _ => ∅ }
  have hT' : V = 0 ∨ QPS2K.Transfer (P := P) R' t D' ε u Pf φ b θA θO := by
    rcases hT with h0 | hT
    · exact Or.inl h0
    · refine Or.inr ⟨?_, hT.released⟩
      have h0 := hT.assigned ∅ (by simp)
      simpa [D'] using h0
  have h' := QPS2K.step_bounds (P := P) R' t cn D' (V := V) (W' := W') (ε := ε) (u := u) (Γ := Γ)
    (Rt := Rt) (Ro := Ro) (Rp := Rp) (θA := θA) (θO := θO) (m := m) (Pf := Pf) (φ := φ) (b := b)
    (old := old) (weights := weights) (ua := ua) (uo := uo) (up := up)
    hV hε hε1 hu hΓ0 hΓ hD hRt hRo hRp hC ⟨hF.ord, hF.pend⟩ ⟨hR.table, hR.ord, hR.pend⟩ hT'
    ⟨hResp.nonneg, hResp.unweighted, hResp.weighted⟩ hB
  have hE : 0 ≤ ε ^ (u * (Pf b : ℝ)) := Real.rpow_nonneg hε.le _
  have hnorm : V * (1 + θA) * ε ^ (u * (Pf b : ℝ)) + 2 * Rt * D.weightedMass weights b ≤
      (V * (1 + θA) + 2 * Rt * m) * ε ^ (u * (Pf b : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hResp.weighted (mul_nonneg zero_le_two hRt)
    nlinarith
  have hSA := ((atom_sector_T R' t cn D ua uo up hV hD hC hR hT).trans hnorm).trans
    (mul_le_mul_of_nonneg_right hB.atom hE)
  exact ⟨atom_envelope_T R' t cn D hε hD hResp hB.point hC hSA, h'.oEnv, h'.pEnv, hSA,
    h'.oSector, h'.pSector⟩

end QFGeoPKStep
