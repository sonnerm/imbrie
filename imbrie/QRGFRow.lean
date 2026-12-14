import imbrie.QPGhERun
import imbrie.QPGeoFzRows
import imbrie.QPDRA2Ext
import imbrie.QPFRow
import imbrie.QPFRowRad
import imbrie.QUBxRowsDR
import imbrie.QUO2aRun
import imbrie.QUO2aStmt

/-! # QRGFRow · the per-row bundle on the FILTERED run (`RowBoundGR` / `RowBoundD` generic in the filter `fl`)

Log: `imbrie/QR_GF_log.md` §1.2. New file; nothing edited.

`QPFRowRad.RowBoundGR` and `QPGeoFz.RowBoundD` read the run only through `val`, `PhiR`, `piR`. Here they are restated
with `valF ρ fl`, `PhiFR fl`, `piFR fl` (`QPGhERun` §4): `LeadGaugeFGR`, `SensPsiFGR`, `FrozenPsiFGR`,
**`RowBoundFGR`**, **`RowBoundDF`**. `ProdGR`, `ClosureG`, `WDecay` read no run and are reused.

* **`bound_of_rowBoundFGR`**: the pair bound for `valF ρ fl − lead` (the conclusion the certificate consumes);
* **`rowBoundFGR_of_DF`**: decay form ⇒ bundle at the rates of the kinds (proof of `QPGeoFz.rowBoundGR_of_D`);
* **`rowBoundFGR_id_iff`**, **`rowBoundDF_id_iff`**: at the identity filter they ARE route C's bundles. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open QUO2aRun QUO2a QPDRA2

namespace QRGF
open QPFRow QPFRowRad QPGhE QPGeoFz QUBxRowsDR

section Stmts
variable {ρ : FormalRow} (fl : FltG ρ) (rt : RouteG ρ)

/-- The gauge clause of a frame-dependent leading part, filtered frames. -/
def LeadGaugeFGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (lead : (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ x ∈ D, Lam x (piFR fl rt x x) = lead x) ∧ ∀ x y, Pr x y → Lam y (piFR fl rt x y) = lead y

/-- P5 for `Ψ = Φ_F − Lam` on a pair set (filtered run). -/
def SensPsiFGR (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ) : Prop :=
  (∀ b ∈ IxG rt, ∀ y ∈ D, 0 ≤ J b y) ∧
    ∀ x y, Pr x y →
      |(PhiFR fl rt y (piFR fl rt x y) - Lam y (piFR fl rt x y)) -
        (PhiFR fl rt y (piFR fl rt x x) - Lam y (piFR fl rt x x))| ≤
        ∑ b ∈ IxG rt, J b y * dist (piFR fl rt x y b) (piFR fl rt x x b)

/-- P4 for `Ψ = Φ_F − Lam` on a pair set (filtered run). -/
def FrozenPsiFGR (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ)
    (S : Finset ρ.κ) (β : ρ.κ → ℝ) : Prop :=
  ∀ x y, Pr x y →
    |(PhiFR fl rt y (piFR fl rt x x) - Lam y (piFR fl rt x x)) -
      (PhiFR fl rt x (piFR fl rt x x) - Lam x (piFR fl rt x x))| ≤ rho S β x y

theorem leadGaugeFGR_id_iff (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (lead : (ρ.κ → ℝ) → ℝ) :
    LeadGaugeFGR (fun _ _ => id) rt D Pr Lam lead ↔ LeadGaugeGR rt D Pr Lam lead := by
  unfold LeadGaugeFGR LeadGaugeGR piFR piR
  simp only [piFG_id]

theorem sensPsiFGR_id_iff (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ) :
    SensPsiFGR (fun _ _ => id) rt D Pr Lam J ↔ SensPsiGR rt D Pr Lam J := by
  unfold SensPsiFGR SensPsiGR PhiFR piFR PhiR piR
  simp only [PhiFG_id, piFG_id]

theorem frozenPsiFGR_id_iff (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ)
    (S : Finset ρ.κ) (β : ρ.κ → ℝ) :
    FrozenPsiFGR (fun _ _ => id) rt Pr Lam S β ↔ FrozenPsiGR rt Pr Lam S β := by
  unfold FrozenPsiFGR FrozenPsiGR PhiFR piFR PhiR piR
  simp only [PhiFG_id, piFG_id]

end Stmts

/-- **The per-row bundle on the filtered run** (`QPFRowRad.RowBoundGR` with `valF`, `PhiFR`, `piFR`). -/
def RowBoundFGR (ρ : FormalRow) (fl : FltG ρ) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ) (rate : ρ.κ → ℝ) : Prop :=
  ∃ (rt : RouteG ρ) (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ)
    (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (N : Bix → ρ.κ → ℝ) (β : ρ.κ → ℝ),
    GaugeFGR fl rt D Pr ∧ LeadGaugeFGR fl rt D Pr Lam lead ∧ SensPsiFGR fl rt D Pr Lam J ∧
      EndFGR fl rt Pr S M ∧ ProdGR rt D S J M N ∧ FrozenPsiFGR fl rt Pr Lam S β ∧ ClosureG rt S β N rate

/-- **The per-row bundle in decay form on the filtered run** (`QPGeoFz.RowBoundD` with `valF`, `PhiFR`, `piFR`). -/
def RowBoundDF (ρ : FormalRow) (fl : FltG ρ) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop)
    (lead : (ρ.κ → ℝ) → ℝ) (S : Finset ρ.κ) (kind : ρ.κ → PK) (C : I1BRun.Consts) (dstar : ℝ)
    (Ld : Ledg) : Prop :=
  ∃ (rt : RouteG ρ) (Lam : (ρ.κ → ℝ) → (Bix → Frm ρ.L) → ℝ) (J : Bix → (ρ.κ → ℝ) → ℝ)
    (M : Bix → (ρ.κ → ℝ) → ρ.κ → ℝ) (β : ρ.κ → ℝ),
    GaugeFGR fl rt D Pr ∧ LeadGaugeFGR fl rt D Pr Lam lead ∧ SensPsiFGR fl rt D Pr Lam J ∧
      EndFGR fl rt Pr S M ∧ FrozenPsiFGR fl rt Pr Lam S β ∧ (∀ k ∈ S, β k ≤ betaFz C dstar (kind k)) ∧
      WDecay rt D S J M Ld (fun k => floorK C dstar (kind k))

section Assembly
variable {ρ : FormalRow} {fl : FltG ρ} {D : Set (ρ.κ → ℝ)} {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop}

/-- **The pair bound of the filtered row value** from the filtered bundle (proof of `QPFRowRad.bound_of_GR`). -/
theorem bound_of_rowBoundFGR {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {rate : ρ.κ → ℝ}
    (hPD : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D) (h : RowBoundFGR ρ fl D Pr lead S rate) :
    ∀ x y, Pr x y → |(valF ρ fl y - lead y) - (valF ρ fl x - lead x)| ≤ rho S rate x y := by
  obtain ⟨rt, Lam, J, M, N, β, hg, hl, hs, he, hp, hf, hc⟩ := h
  exact bound_of_productFrames Pr D S (fun x => valF ρ fl x - lead x) (IxG rt)
    (fun y p => PhiFR fl rt y p - Lam y p) (piFR fl rt) J M N β rate (fun x y h => (hPD x y h).2) hs.1 hp
    (fun x y h => by
      show valF ρ fl y - lead y = PhiFR fl rt y (piFR fl rt x y) - Lam y (piFR fl rt x y)
      rw [valF_eq_phi fl rt hg h, hl.2 x y h])
    (fun x y h => by
      show valF ρ fl x - lead x = PhiFR fl rt x (piFR fl rt x x) - Lam x (piFR fl rt x x)
      have hx := (hPD x y h).1
      rw [hg.1 x hx, ← phi_piFG ρ fl rt.T rt.cn rt.pv x x, hl.1 x hx])
    hf hs.2 he hc

/-- **Decay form ⇒ filtered bundle at the rates of the kinds** (proof of `QPGeoFz.rowBoundGR_of_D`). -/
theorem rowBoundFGR_of_DF {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {kind : ρ.κ → PK} {C : I1BRun.Consts}
    {dstar : ℝ} {Ld : Ledg} (hL : LedgOK Ld C) (h : RowBoundDF ρ fl D Pr lead S kind C dstar Ld) :
    RowBoundFGR ρ fl D Pr lead S (fun k => (kind k).rate C dstar) := by
  obtain ⟨rt, Lam, J, M, β, hg, hl, hs, he, hf, hβ, dw, hdw, hcnt, hprod⟩ := h
  refine ⟨rt, Lam, J, M, fun b k => dw b k * wDecay Ld (tagB ρ b) (floorK C dstar (kind k)), β,
    hg, hl, hs, he, fun b hb y hy k hk => hprod b hb y hy k hk, hf, fun k hk => ?_⟩
  have hsum : ∑ b ∈ IxG rt, dw b k * wDecay Ld (tagB ρ b) (floorK C dstar (kind k)) ≤
      Ld.ε ^ (Ld.r * floorK C dstar (kind k)) :=
    decay_sum_le (IxG rt) (tagB ρ) (fun b => dw b k) hL.eps_pos hL.eps_lt hL.A_nonneg hL.D_nonneg
      hL.r_nonneg hL.r_le hL.lam_lt (fun b hb => hdw b hb k hk) (hcnt k hk) hL.const
  have h1 := frameFz_ge dstar hL (kind k)
  have h2 := shares_fz_le_rate C dstar (kind k)
  have h3 := hβ k hk
  linarith

end Assembly

section Id
variable (ρ : FormalRow) (D : Set (ρ.κ → ℝ)) (Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop) (lead : (ρ.κ → ℝ) → ℝ)
  (S : Finset ρ.κ)

/-- **At the identity filter the filtered bundle is route C's `RowBoundGR`.** -/
theorem rowBoundFGR_id_iff (rate : ρ.κ → ℝ) :
    RowBoundFGR ρ (fun _ _ => id) D Pr lead S rate ↔ RowBoundGR ρ D Pr lead S rate := by
  unfold RowBoundFGR RowBoundGR
  simp only [gaugeFGR_id_iff, leadGaugeFGR_id_iff, sensPsiFGR_id_iff, endFGR_id_iff, frozenPsiFGR_id_iff]

/-- **At the identity filter the filtered decay bundle is route C's `RowBoundD`.** -/
theorem rowBoundDF_id_iff (kind : ρ.κ → PK) (C : I1BRun.Consts) (dstar : ℝ) (Ld : Ledg) :
    RowBoundDF ρ (fun _ _ => id) D Pr lead S kind C dstar Ld ↔ RowBoundD ρ D Pr lead S kind C dstar Ld := by
  unfold RowBoundDF RowBoundD
  simp only [gaugeFGR_id_iff, leadGaugeFGR_id_iff, sensPsiFGR_id_iff, endFGR_id_iff, frozenPsiFGR_id_iff]

end Id

end QRGF
