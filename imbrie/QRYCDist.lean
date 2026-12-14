import imbrie.QRYC
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2CatDef
import imbrie.QPT2Cover
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.PPDefs
import imbrie.QPBXTCCert
import imbrie.QPBXTCCertPL
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCertY
import imbrie.QUY2Erase
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPGeoFzNum
import imbrie.QPGeoFzDef
import imbrie.QPBXTCLinkF3
import imbrie.QPSpineSel

/-! # QRYCDist · Y1: the distance leaf `HallDistCW` reduced to named leaves

Log: `QR_YC_log.md` §Y1; work order: `QRYCDist_workorder.md`. New file; no existing file edited.

**Verdict (paper, §Y1 of the log).** `DistLinH` holds at a canonical witness choice once the Hall data
have groups of ONE side each, ordered by the position of the assigned endpoint (left to right on the
right side, right to left on the left side; CP2-B §8.4). The reasons:
* guards of the actual history are laminar (cells only coarsen; same-clock guards are disjoint), so the
  affected set `S0` of a row is its changed sites plus the guards meeting them (`S0GuardStmt`); each such
  guard belongs to a core of `csW` and lies in the component of the changed site it meets: `S0` lies in
  the union of the components of the row's changed sites, hence on the inner side of the assigned
  component;
* a later row's block lies in its own component, which is beyond the earlier row's component;
* the four terms of `DistLin` are paid by margins inside components: `u m_v` by the core witness being
  the LEAST-clock live candidate (the endpoint lies in a live candidate of tag `≥ m_v`, whose guard of
  radius `K_A m` is in the component), `v' m_k` by `bbox ⊆ Gd_{cQneed}` and `K_A ≥ cQneed + 3`, `2K Σ m_ℓ`
  and `δ₀ Δpos` by the intermediate components (each at least `2 m_ℓ + 1` sites; `K, δ₀ ≤ 1`).
The Hall data themselves (`HallCapR`: a side and one of `D' ≤ G_H/2` slots per row, distinct components
per side and slot) are the remaining Opus leaf.

**Contents.**
* `sgnB`, `SiteOf`, **`WitSpec`** (a witness with its three margins), **`HallCapP`** (pure Hall data);
* leaf statements `RegOrdStmt`, `S0GuardStmt` (pure), `DistAsmStmt` (pure assembly), `GuardLamF3g`,
  `WitSpecF3g`, `HallCapR` (physical);
* **`hallDistCW_of_leaves`** (proved): `HallDistCW` at F3g from `DistAsmStmt`, `WitSpecF3g`, `HallCapR`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX QPRun QPT2Cat QPT2Cover QPBXTC QPBXTCStop QXFinal3

namespace QRYCDist

open PP CLEx QPBXTCCert QPBXTCCertP QPBXTCCertY QUY2Erase QPBXTCCls QPClsWin QPGeoFz QPBXTCLink QPSpine

/-! ## 1. Pure objects -/

section Pure

/-- The orientation of a side: `+1` on the right (`true`), `-1` on the left. -/
def sgnB (s : Bool) : ℝ := if s then 1 else -1

/-- The sites of the own block of a witness: the free site, or the birth box of a core. -/
def SiteOf (F : RuleFam) (γ : ℝ) (L : ℕ) : OwnW → ℤ → Prop
  | .free s, x => x = s
  | .core b, x => x ∈ QUBxRowsRef.bbox F γ L b.k b.S

/-- **A witness with its margins** for row `h` on side `s` (`U` = the component of the endpoint):
* `OwnOK` and inside `U` (what `OwnAdm` reads);
* (S0 margin) every affected site `z` of `h` has a site `p ∈ U` at least `(K_A − 216) m` beyond it on side `s`;
* (block margin) every block site `x` has a site `q ∈ U` at least `(K_A − K_B) m` behind it on side `s`;
* (width) `U` contains at least `2m + 1` sites,
where `m = tagW o` (`0` for a free witness). -/
def WitSpec (F : RuleFam) (γ : ℝ) (L : ℕ) (G : DRGeoP) (c : T2Class) (cs : List PX.FH.BirthRec)
    (KA KB : ℝ) (tg : PX.FH.BirthRec → ℕ) (h : KRow) (s : Bool) (o : OwnW) : Prop :=
  OwnOK G c h o ∧ InCompW F γ L (Reg cs KA tg (endS h s)) o ∧
  (∀ z ∈ S0 c h, ∃ p ∈ Reg cs KA tg (endS h s),
    (KA - 216) * (tagW F γ o : ℝ) ≤ sgnB s * ((p - z : ℤ) : ℝ)) ∧
  (∀ x : ℤ, SiteOf F γ L o x → ∃ q ∈ Reg cs KA tg (endS h s),
    (KA - KB) * (tagW F γ o : ℝ) ≤ sgnB s * ((x - q : ℤ) : ℝ)) ∧
  ∃ I : Finset ℤ, (∀ y ∈ I, y ∈ Reg cs KA tg (endS h s)) ∧ 2 * tagW F γ o + 1 ≤ I.card

/-- **Hall data, pure form** (CP2-B (8.3)): a side and one of `D'` slots per row, such that two distinct
rows of the same side and slot have distinct assigned endpoint components. -/
def HallCapP (c : T2Class) (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ) (D' : ℕ) : Prop :=
  ∃ (side : Fin c.rows.length → Bool) (slot : Fin c.rows.length → Fin D'),
    ∀ v w, side v = side w → slot v = slot w → v ≠ w →
      Reg cs KA tg (endS (c.rows.get v) (side v)) ≠ Reg cs KA tg (endS (c.rows.get w) (side w))

end Pure

/-! ## 2. Pure leaf statements -/

section PureLeaves

/-- **L1 (components are ordered intervals)**: two distinct components are separated: if `a < b` lie in
distinct components, every site of the component of `a` is left of every site of the component of `b`. -/
def RegOrdStmt : Prop :=
  ∀ (cs : List PX.FH.BirthRec) (KA : ℝ) (tg : PX.FH.BirthRec → ℕ), 0 ≤ KA →
    ∀ a b : ℤ, a < b → Reg cs KA tg a ≠ Reg cs KA tg b →
      ∀ p ∈ Reg cs KA tg a, ∀ q ∈ Reg cs KA tg b, p < q

/-- **L2 (the affected set under laminar guards)**: if the guards of the history are laminar and contain
the quantum intervals, every affected site of `h` is a changed site or lies in a guard (of a birth before
`h.t`) that meets the changed sites. -/
def S0GuardStmt : Prop :=
  ∀ (c : T2Class) (h : KRow),
    (∀ Q ∈ c.hist, ∀ Q' ∈ c.hist, ¬ Disjoint (gS Q) (gS Q') → gS Q ⊆ gS Q' ∨ gS Q' ⊆ gS Q) →
    (∀ Q ∈ c.hist, qS Q ⊆ gS Q) →
    ∀ z ∈ S0 c h, z ∈ act h ∨ ∃ Q ∈ c.hist, Q.k < h.t ∧ z ∈ gS Q ∧ ¬ Disjoint (gS Q) (act h)

/-- **L4 (assembly: Hall data + witnesses with margins ⇒ `DistLinH`)**. Groups = (side, slot), positions =
rank of the assigned endpoint within the group (increasing on the right side, decreasing on the left). -/
def DistAsmStmt : Prop :=
  ∀ (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (G : DRGeoP) (c : T2Class)
    (cs : List PX.FH.BirthRec) (KA KB : ℝ) (tg : PX.FH.BirthRec → ℕ) (D' : ℕ) (u v' K δ0 : ℝ),
    G.dist = distK → 0 < D' → 2 * D' ≤ (kOf T F γ).GH → (∀ b : PX.FH.BirthRec, 0 < (F.P γ).a (b.k + 1)) →
    0 ≤ u → u ≤ KA - 216 → 0 ≤ v' → v' + 1 ≤ KA - KB → 0 ≤ K → K ≤ 1 → 0 ≤ δ0 → δ0 ≤ 1 →
    ∀ (side : Fin c.rows.length → Bool) (slot : Fin c.rows.length → Fin D'),
      (∀ v w, side v = side w → slot v = slot w → v ≠ w →
        Reg cs KA tg (endS (c.rows.get v) (side v)) ≠ Reg cs KA tg (endS (c.rows.get w) (side w))) →
      ∀ own : Fin c.rows.length → OwnW,
        (∀ v, WitSpec F γ L G c cs KA KB tg (c.rows.get v) (side v) (own v)) →
        ∃ H : HallD T F γ c cs KA tg, (∀ v, H.side v = side v) ∧ OwnAdm F γ L G H own ∧
          DistLinH F γ L e G H own u v' K δ0

end PureLeaves

/-! ## 3. Physical leaf statements (generic family) -/

section PhysLeaves
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ) (T2 : T2Par) (G : DRGeoP) (k : YConsts)
  (pr : ClsPar) (zs ps : ZsO F γ)

/-- **L3 (guards are laminar)** on the local history of every key, on the unit box. -/
def GuardLam : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx), AJGood.UnitBox ω →
    ∀ Q ∈ histF F γ L ω j i, ∀ Q' ∈ histF F γ L ω j i,
      ¬ Disjoint (gS Q) (gS Q') → gS Q ⊆ gS Q' ∨ gS Q' ⊆ gS Q

/-- **L5 (witnesses with margins)**: every row of the record of `selY k (clsW pr zs ps)` has, on each side,
a witness with the margins of `WitSpec` (constant `K_B` of the block margin). -/
def WitSpecR (KB : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∀ (v : Fin (recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.length) (s : Bool), ∃ o,
          WitSpec F γ L G (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) (csW F γ ω j i τ) pr.KA KB (tgF F γ)
            ((recY F γ k (clsW F γ pr zs ps) L ω j i t τ).rows.get v) s o

/-- **L6 (Hall data; CP2-B §8.2–8.3, BY §3.6) — Opus**: at every surviving term of every capped shell the
record has Hall data with at most `G_H / 2` slots per side. -/
def HallCapR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 →
        ∃ D' : ℕ, 0 < D' ∧ 2 * D' ≤ (kOf T2 F γ).GH ∧
          HallCapP (recY F γ k (clsW F γ pr zs ps) L ω j i t τ) (csW F γ ω j i τ) pr.KA (tgF F γ) D'

variable {F γ cut T2 G k pr zs ps}

/-- **`HallDistCW` from the assembly, the witnesses and the Hall data** (generic family, any constants
with the bounds of `DistAsmStmt`). -/
theorem hallDistCW_of_parts {KB u v' K δ0 : ℝ} (hA : DistAsmStmt) (hG : G.dist = distK)
    (ha : ∀ b : PX.FH.BirthRec, 0 < (F.P γ).a (b.k + 1)) (hu0 : 0 ≤ u) (hu : u ≤ pr.KA - 216) (hv0 : 0 ≤ v') (hv : v' + 1 ≤ pr.KA - KB) (hK0 : 0 ≤ K)
    (hK : K ≤ 1) (hδ0 : 0 ≤ δ0) (hδ : δ0 ≤ 1)
    (hW : WitSpecR F γ cut G k pr zs ps KB) (hC : HallCapR F γ cut T2 k pr zs ps) :
    QRYC.HallDistCW F γ cut T2 G k pr zs ps u v' K δ0 := by
  intro L ω j i t hf τ hτ hne _
  obtain ⟨D', hD0, hD, side, slot, hsep⟩ := hC L ω j i t hf τ hτ hne
  choose own hown using fun v => hW L ω j i t hf τ hτ hne v (side v)
  obtain ⟨H, -, hadm, hdl⟩ := hA T2 F γ L (key F γ ω L j i) G _ _ pr.KA KB (tgF F γ) D' u v' K δ0 hG hD0
    hD ha hu0 hu hv0 hv hK0 hK hδ0 hδ side slot hsep own hown
  exact ⟨H, own, hadm, hdl⟩

end PhysLeaves

/-! ## 4. At F3g with the frozen constants -/

section F3g
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec]

/-- **Y1 at the frozen constants from its leaves**: `DistAsmStmt` (pure), `WitSpecR` at
`K_B = cQneed + 1` and `HallCapR`, for `K_A ≥ cQneed + 3` (the chosen `K_A = 320000` qualifies). -/
theorem hallDistCW_of_leaves {P : DisorderLaw} {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (ι : T2Class → KRow → PX.FH.BirthRec → Prop) {KA p' : ℝ}
    (hK : QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 3 ≤ KA)
    (zs ps : ZsO (F3g Crec P QUConst.qStar) γ) (hA : DistAsmStmt)
    (hW : WitSpecR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (geoI (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec) (prPaper KA p') zs ps
      (QPDRP9.cQneed (F3g Crec P QUConst.qStar) + 1))
    (hC : HallCapR (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (QPBXY.kTg Crec) (prPaper KA p') zs ps) :
    QRYC.HallDistCW (F3g Crec P QUConst.qStar) γ (cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (T3g Crec P QUConst.qStar) (geoI (F3g Crec P QUConst.qStar) γ ι) (QPBXY.kTg Crec) (prPaper KA p') zs ps
      (uFzg Crec P γ) (vFzg Crec P γ) (KFzg Crec P γ) (δFzg Crec P γ) := by
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩, ⟨hK0, hK1⟩, ⟨hδ0, hδ1⟩⟩ := consts_le_oneg (Crec := Crec) P hγ
  have hc : QPDRP9.cQneed (F3g Crec P QUConst.qStar) = 1784109 / 7 := QUConst.cQneed_F3g P QUConst.qStar
  have hKA : (prPaper KA p').KA = KA := rfl
  refine hallDistCW_of_parts hA rfl (fun b => (F3g Crec P QUConst.qStar).par.a_pos (b.k + 1)) hu0.le ?_ hv0.le ?_ hK0.le hK1 hδ0.le hδ1 hW hC
  · rw [hKA]; rw [hc] at hK; linarith
  · rw [hKA]; linarith

end F3g

end QRYCDist
