import imbrie.QRM12
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.QPFRowII
import imbrie.QPBXTCCertP
import imbrie.QPGeoFzDef
import imbrie.QPT2CatDef
import imbrie.QPFRowRad
import imbrie.QUBxRowsDR
import imbrie.QPBXTCCert
import imbrie.QXFinal3
import imbrie.QPSpineSel
import imbrie.QPBXTCLinkF3

/-! # QRM12I · ι*: what M12's frame route needs of the untested births a kept Type II row reads; §2.1

Round of 2026-12-09, prefix `QRM12` (sub-item `I`). Log: `QR_M12I_log.md`. New file; no existing file edited.

**§1 ι\* (the inert predicate M12 needs).** `coneR sp k t = Σ_{k ≤ i < t} sp i` is the influence radius, in
sites, of a birth of clock `k` by the row's clock `t`, at a per-clock spread `sp i` (item width at clock `i`
plus the guard of a clock-`i` birth that absorbs an item: one hop per clock). `inertC sp c h b`: the guard of
`b` is farther than `coneR sp b.k h.t` from the row's window. Equivalently, the FORWARD influence cone of `b`
and the BACKWARD read cone of the window are disjoint at every clock in `[b.k, h.t]`. Proved here:
* `inertC_of_inertK` (a margin `mI a_{t+1}` larger than the cone radius gives ι*), and its converse failure
  `inertK_not_inertC`: once one clock's spread exceeds `12 a_{t+1}` (on paper a guard hop of clock `t−1` is
  `≈ 216 a_t ≥ 108 a_{t+1}`), the documented `inertK 12` does not give ι* (explicit birth and row).
* ι only enters `geo` through `ReadCov ⊆ AdmP`, a hypothesis: `admP_anti` / `frozenDataII_anti`. So the
  `geo` leaf is easiest at the smallest ι and hardest at `ι = ⊤`.

**§2 The route at ι\*: cone demotion costs nothing in Lean.** `withTst ρ T` (freeze only the tested births
with `T`) is a `FormalRow` with the same row value, domain and κ; `RowBoundD` does not read `tst`, so a
`RowData` of the demoted row gives `RowBoundD` of the row (`rowBoundD_of_data_sub`; no re-proof of P6 or the
gauge: the generic lemmas are instantiated at `withTst ρ T`). `inCone sp h`: the tested births whose guard
meets the read cone. `not_inCone_of_inertC` (an ι\*-inert birth is outside it), `inCone_of_meet` (the own
pivot is inside it). `FrozenDataIIC` (the M12 leaf on the cone-demoted rows), `frozenRowsJD_of_dataC`,
`allRec_frozenRowsJD_of_dataC`, **`geoOpenRg_of_dataC`** (the `geo` input).

**§3 §2.1 of `QR_M12_log.md`.** `sep_pad` / `sep_boxU`: a site outside the padded guard of a birth is at
distance `≥ pad + 1` from its quantum interval; so a pivot `b_w` whose box is disjoint from `v`'s box does not
read `v`'s boundary bond `(hi_v, 2)` at short range (the V6 example as posed cannot occur). `caseA_far`: if
`b_w`'s quantum interval is in `v`'s affected set, the safe-pivot clause (iii) puts it at distance
`≥ d* m_v + 1` from `v`'s box, i.e. at floor `≥ m_v` (at `d* = C♯ = 2`): `caseA_floor`.
-/

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Finset

namespace QRM12
open MBL ImbrieModel PX QPRun QUO2aRun QPFRow QPBXTCCertP QPGeoFz QPT2Cat

/-! ## 1. ι* -/

section Inert

/-- **The influence radius** of a birth of clock `k` by clock `t`, at the per-clock spread `sp`. -/
def coneR (sp : ℕ → ℝ) (k t : ℕ) : ℝ := ∑ i ∈ Finset.Ico k t, sp i

/-- **ι\*** (the cone inertness): the guard of `b` is farther from the window of `h` than the influence
radius of `b` by `h`'s clock. -/
def inertC (sp : ℕ → ℝ) : T2Class → KRow → PX.FH.BirthRec → Prop :=
  fun _ h b => ∀ q ∈ gS b, ∀ y ∈ win h, coneR sp b.k h.t < |((q - y : ℤ) : ℝ)|

theorem coneR_nonneg {sp : ℕ → ℝ} (hsp : ∀ i, 0 ≤ sp i) (k t : ℕ) : 0 ≤ coneR sp k t :=
  Finset.sum_nonneg fun i _ => hsp i

/-- **`inertK` with a margin above the cone radius gives ι\*.** -/
theorem inertC_of_inertK {F : RuleFam} {γ mI : ℝ} {sp : ℕ → ℝ} {c : T2Class} {h : KRow}
    {b : PX.FH.BirthRec} (hc : coneR sp b.k h.t < mI * ((F.P γ).a (h.t + 1) : ℝ))
    (hI : inertK F γ mI c h b) : inertC sp c h b :=
  fun q hq y hy => lt_of_lt_of_le hc (hI q hq y hy)

/-- A guard site within the cone radius of a window site breaks ι\*. -/
theorem not_inertC_of_near {sp : ℕ → ℝ} {c : T2Class} {h : KRow} {b : PX.FH.BirthRec} {q y : ℤ}
    (hq : q ∈ gS b) (hy : y ∈ win h) (hle : |((q - y : ℤ) : ℝ)| ≤ coneR sp b.k h.t) :
    ¬ inertC sp c h b :=
  fun hI => absurd (hI q hq y hy) (not_lt.2 hle)

/-- The row with window `[0, 0]` at clock `1` (labels irrelevant here). -/
def rowW : KRow := ⟨1, ⟨0, 0, le_rfl⟩, ∅, ∅⟩

/-- A clock-`0` birth with guard the single site `D`. -/
def birthAt (D : ℤ) : PX.FH.BirthRec := ⟨0, ⟨D, D, le_rfl⟩, ⟨D, D, le_rfl⟩, ⟨D, D, le_rfl⟩⟩

/-- **`inertK 12` does not give ι\*** once the spread of clock `t − 1` reaches `12 a_{t+1}` (here `t = 1`):
the birth at distance exactly `12 a_2` from the window is `inertK 12` and not `inertC`. -/
theorem inertK_not_inertC (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ) (c : T2Class)
    (hsp : 12 * ((F.P γ).a 2 : ℝ) ≤ sp 0) :
    inertK F γ 12 c rowW (birthAt (12 * ((F.P γ).a 2 : ℤ))) ∧
      ¬ inertC sp c rowW (birthAt (12 * ((F.P γ).a 2 : ℤ))) := by
  have hd : ∀ q ∈ gS (birthAt (12 * ((F.P γ).a 2 : ℤ))), ∀ y ∈ win rowW,
      |((q - y : ℤ) : ℝ)| = 12 * ((F.P γ).a 2 : ℝ) := by
    intro q hq y hy
    simp only [gS, birthAt, Finset.mem_Icc] at hq
    simp only [win, rowW, Finset.mem_Icc] at hy
    have hq' : q = 12 * ((F.P γ).a 2 : ℤ) := le_antisymm hq.2 hq.1
    have hy' : y = 0 := le_antisymm hy.2 hy.1
    subst hq' hy'
    push_cast
    rw [sub_zero, abs_of_nonneg (by positivity)]
  refine ⟨fun q hq y hy => ?_, ?_⟩
  · rw [hd q hq y hy]
    rfl
  · have hq : 12 * ((F.P γ).a 2 : ℤ) ∈ gS (birthAt (12 * ((F.P γ).a 2 : ℤ))) := by
      simp [gS, birthAt]
    have hy : (0 : ℤ) ∈ win rowW := by simp [win, rowW]
    refine not_inertC_of_near hq hy ?_
    rw [hd _ hq _ hy]
    simpa [coneR, birthAt, rowW] using hsp

end Inert

/-! ### ι enters `geo` only negatively -/

section Anti
variable {T : QPT2Cat.T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- `GeoOKP` does not read `inert`. -/
theorem geoOKP_inert_iff {ι ι' : T2Class → KRow → PX.FH.BirthRec → Prop} {C : I1BRun.Consts} {dstar : ℝ}
    (P : QPBXTCCert.Plan T F γ L e n c C dstar) :
    GeoOKP (QPSpine.geoI F γ ι) P ↔ GeoOKP (QPSpine.geoI F γ ι') P := Iff.rfl

/-- **`AdmP` is antitone in ι**: a smaller inert predicate is a stronger admissibility. -/
theorem admP_anti {ι ι' : T2Class → KRow → PX.FH.BirthRec → Prop} (hι : ∀ c h b, ι c h b → ι' c h b)
    {C : I1BRun.Consts} {dstar : ℝ} {P : QPBXTCCert.Plan T F γ L e n c C dstar}
    (h : AdmP (QPSpine.geoI F γ ι) P) : AdmP (QPSpine.geoI F γ ι') P :=
  ⟨h.1, fun r hr b hb hk => (h.2 r hr b hb hk).imp id (hι c r b)⟩

/-- **So the M12 leaf is antitone in ι** (`ι = ⊤` asks the most of `geo`). -/
theorem frozenDataII_anti {ι ι' : T2Class → KRow → PX.FH.BirthRec → Prop}
    (hι : ∀ c h b, ι c h b → ι' c h b) {Λp : LeadProv} {C : I1BRun.Consts} {dstar : ℝ} {Ld : Ledg}
    (h : FrozenDataII T F γ (QPSpine.geoI F γ ι') Λp C dstar Ld L e n c) :
    FrozenDataII T F γ (QPSpine.geoI F γ ι) Λp C dstar Ld L e n c :=
  fun P hA v o ho => h P (admP_anti hι hA) v o ho

end Anti

/-! ## 2. Cone demotion -/

section Demote
open QPFRowRad QUBxRowsDR

/-- **The row that freezes only the tested births with `T`.** -/
abbrev withTst (ρ : FormalRow) (T : Bix → Prop) : FormalRow := { ρ with tst := fun b => ρ.tst b ∧ T b }

/-- **A `RowData` of the demoted row gives `RowBoundD` of the row** (`RowBoundD` does not read `tst`; the
gap test is asked only at the row's tested births). -/
theorem rowBoundD_of_data_sub {ρ : FormalRow} {T : Bix → Prop} {D : Set (ρ.κ → ℝ)}
    {Pr : (ρ.κ → ℝ) → (ρ.κ → ℝ) → Prop} {lead : (ρ.κ → ℝ) → ℝ} {S : Finset ρ.κ} {kind : ρ.κ → PK}
    {C : I1BRun.Consts} {dstar : ℝ} {Ld : Ledg} (hD : QPGauge.Canon (ρ.F.D ρ.L))
    (hgap : ∀ x ∈ D, ∀ b ∈ bixG ρ, ρ.tst b → GapC (W ρ x) (ρ.emb x) 0 (zG ρ x b.1) b.2 2)
    (hPd : ∀ x y, Pr x y → x ∈ D ∧ y ∈ D) (d : RowData (withTst ρ T) D Pr lead S kind C dstar Ld) :
    RowBoundD ρ D Pr lead S kind C dstar Ld := by
  obtain ⟨rt, Lam, J, M, β, hg, hl, hs, he, hf, hβ, hw⟩ :=
    rowBoundD_of_data (ρ := withTst ρ T) hD (fun x hx b hb ht => hgap x hx b hb ht.1) hPd d
  exact ⟨⟨rt.T, rt.cn, rt.pv⟩, Lam, J, M, β, hg, hl, hs, he, hf, hβ, hw⟩

/-- **The read cone of a row**: births whose guard comes within the influence radius of the window. -/
def inCone (sp : ℕ → ℝ) (h : KRow) (kb : Bix) : Prop :=
  ∃ q ∈ gS (bixRec kb), ∃ y ∈ win h, |((q - y : ℤ) : ℝ)| ≤ coneR sp kb.1 h.t

/-- An ι\*-inert birth is outside the read cone. -/
theorem not_inCone_of_inertC {sp : ℕ → ℝ} {c : T2Class} {h : KRow} {kb : Bix}
    (hI : inertC sp c h (bixRec kb)) : ¬ inCone sp h kb := by
  rintro ⟨q, hq, y, hy, hle⟩
  exact absurd (hI q hq y hy) (not_lt.2 hle)

/-- A birth whose guard meets the window (e.g. the own pivot, whose quantum interval meets `act h`) is in
the read cone. -/
theorem inCone_of_meet {sp : ℕ → ℝ} (hsp : ∀ i, 0 ≤ sp i) {h : KRow} {kb : Bix} {q : ℤ}
    (hq : q ∈ gS (bixRec kb)) (hy : q ∈ win h) : inCone sp h kb :=
  ⟨q, hq, q, hy, by simpa using coneR_nonneg hsp kb.1 h.t⟩

end Demote

/-! ### The Type II leaf on the cone-demoted rows -/

section TypeII
open QPFRowRad QPGeoFz QPBXTCCertP QPBXTCCert QPT2Cat QUBxRowsDR
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (G : DRGeoP) (Λp : LeadProv) (C : I1BRun.Consts) (dstar : ℝ)
  (Ld : Ledg) (sp : ℕ → ℝ)

/-- **The M12 leaf on the cone-demoted rows** (FROZEN, not proved): as `FrozenDataII`, with the row
`rowII … h` replaced by the row that freezes only the tested births of the read cone of `h`. -/
def FrozenDataIIC (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    Nonempty (RowData (withTst (rowII T F γ L e c (c.rows.get v)) (inCone sp (c.rows.get v)))
      (QPGateL.domRGap T F γ L e c)
      (JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)))
      (OwnW.lead Λp L e c (c.rows.get v) o) (QPDR.piv (P.d.pivot (P.d.group v))) (P.kind v) C dstar Ld)

variable {T F γ G Λp C dstar Ld sp}

/-- **`FrozenRowsJD` from the cone-demoted leaf.** -/
theorem frozenRowsJD_of_dataC (hϑ : T.ϑ = T.fp.ϑ) {L : ℕ} (hD : QPGauge.Canon (F.D L)) {e : CD.Key}
    {n : ℕ} {c : T2Class} (h : FrozenDataIIC T F γ G Λp C dstar Ld sp L e n c) :
    FrozenRowsJD T F γ G Λp C dstar Ld L e n c := by
  intro P hA v o ho
  obtain ⟨d⟩ := h P hA v o ho
  exact rowBoundD_of_data_sub hD (fun x hx b _ hb => testGap2_domRGap hϑ (c.rows.get v) x hx b hb)
    (fun _ _ hxy => ⟨hxy.1, hxy.2.1⟩) d

/-- `frozenRowsJD_of_dataC` at every record. -/
theorem allRec_frozenRowsJD_of_dataC {cut : QPBXTCStop.CutFam F γ} (hϑ : T.ϑ = T.fp.ϑ)
    (hD : ∀ L, QPGauge.Canon (F.D L)) (h : AllRec F γ cut (FrozenDataIIC T F γ G Λp C dstar Ld sp)) :
    AllRec F γ cut (FrozenRowsJD T F γ G Λp C dstar Ld) :=
  QRM11.allRec_mono (fun L _ _ _ h' => frozenRowsJD_of_dataC hϑ (hD L) h') h

end TypeII

section Top
open QXFinal3 QPSpine QPBXTCLink QPGeoFz QPBXTCCertP

/-- **`GeoOpenRg` at `F3g Crec P qStar`** (the `geo` field of `QREBRotC.TopInputsQC`) from M11's `SliceHomR`
and the cone-demoted M12 leaf. -/
theorem geoOpenRg_of_dataC (Crec : QRPC.ConstRec) [QRPC.Adm Crec] (P : DisorderLaw) (G : DRGeoP) {γ : ℝ}
    (hγ : (F3g Crec P QUConst.qStar).InRange γ) (Ld : Ledg) (sp : ℕ → ℝ)
    (hS : AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QRM11.SliceHomR (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G (QUFin.Csg Crec hγ) 2))
    (hJ : AllRec (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (FrozenDataIIC (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ G
        (QRM11.prov (T3g Crec P QUConst.qStar) (F3g Crec P QUConst.qStar) γ) (QUFin.Csg Crec hγ) 2 Ld sp)) :
    GeoOpenRg Crec P G hγ Ld :=
  QRM11.geoOpenRg_of Crec P G hγ Ld hS
    (allRec_frozenRowsJD_of_dataC rfl (fun L => QPDFull.Dfull_canon L) hJ)

end Top

/-! ## 3. §2.1: the neighbouring pivot -/

section Sep

/-- **A site outside the padded guard is at distance `≥ pad + 1` from the quantum interval** (`B ⊆ S`). -/
theorem sep_pad {Blo Bhi Slo Shi p q y : ℤ} (hp : 0 ≤ p) (hS : Slo ≤ Blo ∧ Bhi ≤ Shi)
    (hq : ¬ (Slo - p ≤ q ∧ q ≤ Shi + p)) (hy : Blo ≤ y ∧ y ≤ Bhi) : (p : ℝ) + 1 ≤ |((q - y : ℤ) : ℝ)| := by
  have h : p + 1 ≤ |q - y| := by
    rcases not_and_or.1 hq with h | h
    · rw [abs_of_neg (by omega)]; omega
    · rw [abs_of_pos (by omega)]; omega
  have h' : ((p + 1 : ℤ) : ℝ) ≤ ((|q - y| : ℤ) : ℝ) := by exact_mod_cast h
  rw [Int.cast_abs] at h'
  push_cast at h' ⊢
  exact h'

variable (F : RuleFam) (γ : ℝ)

/-- **The V6 boundary read cannot occur**: a site `q` outside the unclipped box of a birth `b` (with
`B ⊆ S`) is at distance `≥ padK b.k + 1` from its quantum interval. So any dependence of `b`'s birth matrix
on a coordinate at `q` runs through an item of length `≥ padK + 1`. -/
theorem sep_boxU {b : PX.FH.BirthRec} (hBS : b.S.lo ≤ b.B.lo ∧ b.B.hi ≤ b.S.hi) {q y : ℤ}
    (hq : q ∉ boxU F γ b) (hy : y ∈ qS b) : ((padK F γ b.k : ℤ) : ℝ) + 1 ≤ |((q - y : ℤ) : ℝ)| := by
  simp only [boxU, Finset.mem_Icc] at hq
  simp only [qS, Finset.mem_Icc] at hy
  exact sep_pad (Int.natCast_nonneg _) hBS hq hy

/-- **Case A of §2.1**: an affected site of the row outside the own pivot's quantum interval (e.g. a site of
the quantum interval of a neighbouring pivot whose guard meets the affected set) is at distance
`≥ d* m_v + 1` from every site of the own pivot's unclipped box (safe-pivot clause (iii)). -/
theorem caseA_far {dstar : ℝ} {c : T2Class} {h : KRow} {b : PX.FH.BirthRec} (hs : safeK F γ dstar c h b)
    {q y : ℤ} (hq : q ∈ boxU F γ b) (hy : y ∈ S0 c h) (hyb : y ∉ qS b) :
    dstar * ((F.P γ).a (b.k + 1) : ℝ) + 1 ≤ |((q - y : ℤ) : ℝ)| :=
  hs.2.2 q hq y (Finset.mem_sdiff.2 ⟨hy, hyb⟩)

/-- **The floor of case A**: at `d* = C♯ = 2` an item joining the own box to such a site has grade
`≥ dist / C♯ ≥ m_v + 1/2` (grade-distance hierarchy, DR (8.5)–(8.6)). -/
theorem caseA_floor {c : T2Class} {h : KRow} {b : PX.FH.BirthRec} (hs : safeK F γ 2 c h b)
    {q y : ℤ} (hq : q ∈ boxU F γ b) (hy : y ∈ S0 c h) (hyb : y ∉ qS b) :
    ((F.P γ).a (b.k + 1) : ℝ) + 1 / 2 ≤ |((q - y : ℤ) : ℝ)| / 2 := by
  have := caseA_far F γ hs hq hy hyb
  linarith

end Sep

end QRM12
