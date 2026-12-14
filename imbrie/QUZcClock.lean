import imbrie.QUZcRun
import imbrie.QULbHist
import imbrie.PPDefs
import imbrie.QUGSepHist

/-! # QUZcClock · the clock hypotheses of the completed run in zone form (consumer (b): `CClockGR.rest`)

Block `QUZc`, round D2. Log: `imbrie/QU_ZC_log.md`.

Copies, with the support fields replaced by `QUSv.ZInv` at zones:
* `AsgStZ` (`QULb.AsgStR` without `aop`, `pop`), `StepRestZ` (`StepRestR` with `osup`, `psup` replaced by
  `ZInv`), `guardSepZ_of`, `cellInj_of_hist`, `stepSt2Z_of` (`QULb.guardSepR_of`, `stepSt2R_of`);
* `CClockGZ`, `CRunCGZ` (`CClockGR`, `CRunCGR`: `pass : PassCZ`, `rest : StepRestZ`), `CRunCGZ.toCRunCZ`;
* QULbRun's twins: `CClockZ`, `CRunCZ`, `CRunZ`, `locCZ`, `midCZ`, `asgIn_of_clockZ`, `TwoRunsZ`
  (`loc`, `midLoc`, `birthLoc`).
Not ported (row-witness specific, they only transport the above through `RowWit`): `crunCR_wit`,
`crunCR_loc`, `T1RunsGR`, `T1LocGR`, `stepSt2R_rlvT1`, `stepSt2R_rlvAdm`, `stepSt2R_two`; see the log. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZ.C

open MBL ImbrieModel PP PX PX.PW PX.FH PX.RS PX.RP QUGSep QULb

variable {L : ℕ}

/-! ## 1. The state part of `GuardSepZ` -/

/-- **`QULb.AsgStR` without `aop`, `pop`**: the booking clauses at one intermediate state, relative to the
value box `V`. -/
structure AsgStZ (P : Params) (Z : GState L) (bs : List (Iv × Iv × Iv)) (V : Finset (Fin L)) : Prop where
  asg : ∀ c ∈ bs, (clip L c.2.1).Nonempty → clip L c.2.2 ⊆ V →
    QPGLoc.AsgIn P (clip L c.2.2) Z c.1 c.2.1
  out : ∀ c ∈ bs, (clip L c.2.1).Nonempty → QPGLoc.AsgIn P (clip L c.2.2 ∪ Vᶜ) Z c.1 c.2.1

theorem AsgStZ.of_R {P : Params} {Z : GState L} {bs : List (Iv × Iv × Iv)} {V : Finset (Fin L)}
    (h : AsgStR P Z bs V) : AsgStZ P Z bs V := ⟨h.asg, h.out⟩

/-- **`QULb.StepRestR` in zone form**: `osup`, `psup` replaced by the zone invariant of the first state,
and the zone invariant of the second (needed by `nearStep_ofZ`). -/
structure StepRestZ (P : Params) (Z Z' : GState L) (bs : List (Iv × Iv × Iv)) (V Zn Zn' : Finset (Fin L)) :
    Prop where
  z : QUSv.ZInv Zn Z.st
  z' : QUSv.ZInv Zn' Z'.st
  hV : V ⊆ Zn
  hV' : V ⊆ Zn'
  st : AsgStZ P Z bs V
  st' : AsgStZ P Z' bs V

theorem StepRestZ.of_R {P : Params} {Z Z' : GState L} {bs : List (Iv × Iv × Iv)} {V Zn Zn' : Finset (Fin L)}
    (h : StepRestR P Z Z' bs V) (z : QUSv.ZInv Zn Z.st) (z' : QUSv.ZInv Zn' Z'.st) (hV : V ⊆ Zn)
    (hV' : V ⊆ Zn') : StepRestZ P Z Z' bs V Zn Zn' :=
  ⟨z, z', hV, hV', AsgStZ.of_R h.st, AsgStZ.of_R h.st'⟩

/-- **`QULb.guardSepR_of`**: `GuardSepZ` from the booking clauses and the register at the births of
clock `k` of a `SepList` with `B ⊆ S`. -/
theorem guardSepZ_of {P : Params} {Z : GState L} {l : Hist} {k : ℕ} {V : Finset (Fin L)}
    (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S) (st : AsgStZ P Z (l.trips k) V) :
    QUSv.GuardSepZ P Z (l.trips k) V := by
  refine ⟨st.asg, st.out, disj_of_sep hl k, fun c hc => ?_⟩
  obtain ⟨β, hβ, -, rfl⟩ := mem_trips hc
  exact hBS β hβ

/-- **The injectivity of `oCell`** (`GuardSepR.cellInj`) from the register and the history, as in
`QULb.guardSepR_of`. -/
theorem cellInj_of_hist {l : Hist} {k : ℕ} {x : CC} (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hd : x.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hS : ∀ β ∈ l, β.k = k → β.S ∈ x.cells) :
    Function.Injective (oCell (L := L) (l.trips k) x) := by
  have hq : ∀ τ : OTIdx (L := L) (l.trips k), ∃ β ∈ l, β.k = k ∧ (l.trips k).get τ.1 = β.trip :=
    fun τ => mem_trips (List.get_mem _ _)
  refine cellInj_of hd (fun τ => ?_) (fun τ => ?_) (disj_of_sep hl k)
  · obtain ⟨β, hβ, hk, he⟩ := hq τ
    rw [he]
    exact hS β hβ hk
  · obtain ⟨β, hβ, -, he⟩ := hq τ
    rw [he]
    exact hBS β hβ

/-- **`QULb.stepSt2R_of`**: `StepSt2Z` from `StepRestZ`, guards of at most `g` sites and boxes with margin
`2g`. -/
theorem stepSt2Z_of {P : Params} {Z Z' : GState L} {l : Hist} {k : ℕ} {x : CC}
    {K Kv Zn Zn' : Finset (Fin L)} {g : ℕ} (hl : SepList l) (hBS : ∀ β ∈ l, β.B.Sub β.S)
    (hd : x.cells.Pairwise (fun c c' => ¬ c.Meets c')) (hS : ∀ β ∈ l, β.k = k → β.S ∈ x.cells)
    (hlen : ∀ β ∈ l, β.k = k → β.S.len ≤ g) (hm : Margin K Kv g) (h : StepRestZ P Z Z' (l.trips k) Kv Zn Zn') :
    StepSt2Z P P Z Z' (l.trips k) (l.trips k) x x K Kv Zn Zn' := by
  refine ⟨h.z, h.z', h.hV, h.hV', guardSepZ_of hl hBS h.st, guardSepZ_of hl hBS h.st',
    cellInj_of_hist hl hBS hd hS, cellInj_of_hist hl hBS hd hS, ⟨nbhd K g, boxOK_of_margin ?_ hm⟩⟩
  intro c hc
  obtain ⟨β, hβ, hk, rfl⟩ := mem_trips hc
  exact hlen β hβ hk

/-! ## 2. The clock hypotheses without the history fields -/

section Run
variable (par : I1FRun.Params) (W : I1WRun.WPar) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
  (H : Hist)

/-- **`QULb.CClockGR` in zone form** (register start `I1Geom.reg0`). Zones: `Zy` of the completed state
before the pass, `Zf` of the formal state before the pass (`PassCZ`), `Zq`, `Zq'` of the completed and
formal intermediate states (`StepRestZ`). -/
structure CClockGZ (K Km : ℕ → Finset (Fin L)) (k : ℕ) (Zy Zf Zq Zq' : Finset (Fin L)) : Prop where
  pass : PassCZ par W (K k) (Km k) Zy Zf (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k)
    (QPLR.fZ W D Y0 I1Geom.reg0 H k)
  interC : I1RLRun.InterOK (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))
  interF : I1RLRun.InterOK (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k))
  rest : StepRestZ W.P (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 H k))
    (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 H k)) (H.trips k) (Km k) Zq Zq'

/-- **`QULb.CRunCGR` in zone form.** -/
structure CRunCGZ (K Km : ℕ → Finset (Fin L)) (Zy Zf Zq Zq' : ℕ → Finset (Fin L)) (N : ℕ) : Prop where
  mK : ∀ k, Km k ⊆ K k
  Km1 : ∀ k, K (k + 1) ⊆ Km k
  clock : ∀ k < N, CClockGZ par W D ω o Y0 H K Km k (Zy k) (Zf k) (Zq k) (Zq' k)

end Run

/-- **`CRunCGR` gives `CRunCGZ`** at zones carrying the zone invariants of the four states of each clock
(non-vacuity: the zone fields are the only additions). -/
theorem CRunCGZ.of_R {par : I1FRun.Params} {W : I1WRun.WPar} {D : Diag L} {ω : Disorder} {o : ℤ}
    {Y0 : GState L} {l : Hist} {K Km : ℕ → Finset (Fin L)} {N : ℕ} {Zy Zf Zq Zq' : ℕ → Finset (Fin L)}
    (h : CRunCGR par W D ω o Y0 l K Km N)
    (hy : ∀ k < N, QUSv.ZInv (Zy k) (FC.wRunC par W D ω o Y0 I1Geom.reg0 l k).Y.st)
    (hf : ∀ k < N, QUSv.ZInv (Zf k) (QPLR.fZ W D Y0 I1Geom.reg0 l k).st)
    (hq : ∀ k < N, QUSv.ZInv (Zq k) (FC.wPassC par W (FC.wRunC par W D ω o Y0 I1Geom.reg0 l k)).st)
    (hq' : ∀ k < N, QUSv.ZInv (Zq' k) (I1JPass.gpassF W.P (QPLR.fZ W D Y0 I1Geom.reg0 l k)).st)
    (hKy : ∀ k < N, Km k ⊆ Zy k) (hKy' : ∀ k < N, Km k ⊆ Zf k)
    (hKq : ∀ k < N, Km k ⊆ Zq k) (hKq' : ∀ k < N, Km k ⊆ Zq' k) :
    CRunCGZ par W D ω o Y0 l K Km Zy Zf Zq Zq' N :=
  ⟨h.mK, h.Km1, fun k hk => ⟨⟨(h.clock k hk).pass.lg, (h.clock k hk).pass.nearC,
      (h.clock k hk).pass.nearF,
      ValStZ.of_valSt (h.clock k hk).pass.val (hy k hk) (hf k hk) (hKy k hk) (hKy' k hk)⟩,
    (h.clock k hk).interC, (h.clock k hk).interF,
    StepRestZ.of_R (h.clock k hk).rest (hq k hk) (hq' k hk) (hKq k hk) (hKq' k hk)⟩⟩

end QUZ.C
