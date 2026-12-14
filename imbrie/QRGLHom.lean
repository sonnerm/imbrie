import imbrie.QRM12N3
import imbrie.QRYShH
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QUO2aRun
import imbrie.QPFRowII
import imbrie.QPFRowGenEnd
import imbrie.QPFRowRad
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.I1RLDefs
import imbrie.QRM11L
import imbrie.SLRows

/-! # QRGLHom · `HomOwnStmt` (H1): the gauge-copy half (a), the generalized locality, and (b) + assembly

Log: `imbrie/QR_GLHS_log.md` §2. New file; no existing file edited.

`QRM12N.HomOwnStmt P v o` asks, at the cone-demoted row `ρ = rowC … (c.rows.get v)` and the joint pairs
`y = dilB piv u x` of `v`'s group, that every frozen birth `b` with `bbox_b ⊆ bbox_o ∩ QuC e` be homogeneous:
`KgCG ρ x y b = u • KbG ρ x b` for some `u > 0`. The route (`QR_GEOL_log.md` §1):

* **(a) gauge copy = own run at `y`** (`HomGaugeAt`, FROZEN): `KgCG ρ x y b = KbG ρ y b`. The gauge run differs
  from the run at `y` only at tested births (aligned frames `rotAc ref_x K`, canonical tables). At a tested
  birth nested in `bbox_v` the aligned frame IS the own frame at `y` (`rotAc_smul_pos`, `rotAc_rule`,
  `DScale`), the canonical table IS the own table (`TabCanonG` at `y`); a tested birth in the dependence cone
  of `b` is nested in `bbox_b ⊆ bbox_v` (Lemma R; the pad difference `5087 m_v ≥ 127 m_v + reach`).
  `HomGaugeStmt` packages it with its hypotheses (canonical rule, `AdmP`, the own witness, (TC) on `D`).
* **generalized locality** (`BirthLocHomR`, FROZEN): M11L's `BirthLocOwnR` for every birth `b` of the history
  with `bbox_b ⊆ bbox_v` (`v`'s own core), at clocks below the row's.
* **(b), proved** (`kbG_dil`): `KbG ρ y b = u_v • KbG ρ x b` from `BirthLocHomR`, `QRYShH.agree_dil` and M11L's
  `RunScl` (through `QRM11L.kbHomU_of_runScl`).
* **Assembly, proved**: `homOwnStmt_of_gauge` (`HomOwnStmt P v (.core bv)` from (a), `BirthLocHomR`, `RunScl`,
  `AdmP`, `CoreOwnAtP G P v bv`); `homOwnStmt_free` (`.free` witnesses: vacuous); `homOwnStmt_of`.

**`HomOwnStmt` is NOT true for an arbitrary own witness `o`** (log §2.1): `HomOwn (.core bv)` reads only
`bbox_bv`; if `bv` is not `v`'s own core, a frozen birth inside `bbox_bv` can straddle `v`'s block and an
undilated one. The assembly takes `CoreOwnAtP G P v bv`; consumers must use `o = .core bv` with that witness.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def QUO2aRun

namespace QRGLHom
open QPFRow QPFRowGen QPFRowRad SLRows QPBXTCCertP QPBXTCCert QPT2Cat I1RLDefs QRM11L QRM12N

/-! ## 1. The frozen statements -/

section Stmts
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (sp : ℕ → ℝ)

/-- **Generalized locality (FROZEN, not proved)**: M11L's `BirthLocOwnR` for every birth `b` of the class's
history nested in the birth box of `v`'s own core `bv`, at a clock below the row's. Same paper proof (CP_W10
§4.2: the dependence cone of `K_b` lies in `bbox_b`); `BirthLocOwnR` is the case `b = bv` (given
`bv ∈ c.hist`). True on paper at the classes of actual records. -/
def BirthLocHomR (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (bv : PX.FH.BirthRec),
    CoreOwnAtP G P v bv → ∀ b ∈ c.hist, b.k < (c.rows.get v).t →
      QUBxRowsRef.bbox F γ L b.k b.S ⊆ QUBxRowsRef.bbox F γ L bv.k bv.S →
      ∀ ω ω' : Disorder, AgreeRd F γ L b ω ω' →
        QPGLoc.BirthLoc (WT F T.fp γ ω).P (WT F T.fp γ ω').P (zD T F γ L e c ω b.k) (zD T F γ L e c ω' b.k)
          b.C b.B

/-- **(a) at one own witness**: at the cone-demoted row of `v` and the joint pairs of `v`'s group, the gauge
copy's birth matrix of every frozen birth inside `bbox_bv ∩ QuC e` is the run's own birth matrix at `y`. -/
def HomGaugeAt {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {C : I1BRun.Consts} {dstar : ℝ}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (bv : PX.FH.BirthRec) : Prop :=
  ∀ x y, JointP (QPGateL.domRGap T F γ L e c) (P.d.pivot (P.d.group v)) x y →
    ∀ kb ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
      HomOwn F γ L e (.core bv) (bixRec kb) →
        QRRA.KgCG (rowC T F γ sp L e c (c.rows.get v)) x y kb = KbG (rowC T F γ sp L e c (c.rows.get v)) y kb

/-- **(b)'s conclusion at one own witness** (proved below from `BirthLocHomR` and `RunScl`: `kbG_dil`): every
frozen birth inside `bbox_bv ∩ QuC e` has its own birth matrix multiplied by `u_v` under a joint dilation. -/
def HomOwnDil {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class} {C : I1BRun.Consts} {dstar : ℝ}
    (P : Plan T F γ L e n c C dstar) (v : Fin c.rows.length) (bv : PX.FH.BirthRec) : Prop :=
  ∀ u : Fin c.rows.length → ℝ, (∀ w, 0 < u w) → ∀ x : crd (QuC e) → ℝ,
    ∀ kb ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))),
      HomOwn F γ L e (.core bv) (bixRec kb) →
        KbG (rowC T F γ sp L e c (c.rows.get v)) (dilB (P.d.pivot (P.d.group v)) u x) kb =
          (u v : ℂ) • KbG (rowC T F γ sp L e c (c.rows.get v)) x kb

/-- **(a) (FROZEN, not proved)**: with a canonical AND scale-invariant rule (`Canon` alone does not fix `D.U`
on degenerate blocks, so it does not give `D.U (u A) = D.U A`), at an admissible plan, at `v`'s own core
`bv`, with (TC) at every point of `D_c^{gap}` (the residual `TabCanonG` that `QRM12N.sensOff_of_S2Res` also
takes) and with (b)'s conclusion `HomOwnDil` (used at the nested tested births of the dependence cone):
`HomGaugeAt`. What remains open in it is the two-run comparison gauge copy / own run at the same `y`, which
differ only at tested births: nested ones carry equal frames and tables (by the inputs), the others lie
outside the dependence cone of `b` (Lemma R, pad nesting). -/
def HomGaugeStmt (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  QPGauge.Canon (F.D L) → DScale (F.D L) → ∀ P : Plan T F γ L e n c C dstar, AdmP G P →
    ∀ (v : Fin c.rows.length) (bv : PX.FH.BirthRec), CoreOwnAtP G P v bv →
      (∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
        QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v))
          (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j) →
      HomOwnDil T F γ sp P v bv → HomGaugeAt T F γ sp P v bv

end Stmts

/-! ## 2. (b): the run's own birth matrix at a joint pair (proved) -/

section B
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {sp : ℕ → ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

/-- The own birth matrix at the cone-demoted row is the class's `KBd` at the sample's disorder. -/
theorem kbG_rowC (h : KRow) (x : crd (QuC e) → ℝ) (kb : Bix) :
    KbG (rowC T F γ sp L e c h) x kb = KBd T F γ L e c (bixRec kb) (ofSample (QuC e) x) := by
  unfold KbG QPFRow.zG KBd zD
  rw [QPFRow.runG_own]
  rfl

/-- A birth of the history at clock `j`, as a record, lies in the history. -/
theorem mem_hist_of_birthsAt {H : I1Hist.Hist} {j : ℕ} {q : PP.Iv × PP.Iv × PP.Iv}
    (hq : q ∈ I1OpRun.birthsAt H j) : bixRec (j, q) ∈ H := by
  unfold I1OpRun.birthsAt at hq
  obtain ⟨β, hβ, rfl⟩ := List.mem_map.1 hq
  obtain ⟨hβH, hβk⟩ := List.mem_filter.1 hβ
  have hk : β.k = j := of_decide_eq_true hβk
  have : bixRec (j, (β.C, β.B, β.S)) = β := by
    cases β
    simp only [bixRec, Equiv.coe_fn_mk]
    subst hk
    rfl
  rw [this]
  exact hβH

/-- **(b)**: at a joint pair of `v`'s group, a frozen birth inside `bbox_bv ∩ QuC e` (`bv` the own core of `v`)
has its own birth matrix at `y` equal to `u_v` times the one at `x`. -/
theorem kbG_dil {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {n : ℕ}
    (hL : BirthLocHomR T F γ G C dstar L e n c) (hR : ∀ L e c, RunScl T F γ L e c)
    {P : Plan T F γ L e n c C dstar} (hP : AdmP G P) {v : Fin c.rows.length} {bv : PX.FH.BirthRec}
    (hb : CoreOwnAtP G P v bv) (u : Fin c.rows.length → ℝ) (hu : ∀ w, 0 < u w) (x : crd (QuC e) → ℝ)
    {kb : Bix} (hkb : kb ∈ IxG (QRRA.routeAC (rowC T F γ sp L e c (c.rows.get v))))
    (hH : HomOwn F γ L e (.core bv) (bixRec kb)) :
    KbG (rowC T F γ sp L e c (c.rows.get v)) (dilB (P.d.pivot (P.d.group v)) u x) kb =
      (u v : ℂ) • KbG (rowC T F γ sp L e c (c.rows.get v)) x kb := by
  have hmem := (mem_bixG _).1 (Finset.mem_filter.1 hkb).1
  have hhist : bixRec kb ∈ c.hist := by
    obtain ⟨j, q⟩ := kb
    exact mem_hist_of_birthsAt hmem.2
  have hagree := QRYShH.agree_dil hb hH.1 hH.2 u x
  obtain ⟨K, el, hv, hA, hA'⟩ :=
    hL P hP v bv hb (bixRec kb) hhist hmem.1 hH.1 _ _ hagree
  have hloc : KBd T F γ L e c (bixRec kb) (ofSample (QuC e) (dilB (P.d.pivot (P.d.group v)) u x)) =
      KBd T F γ L e c (bixRec kb) (smulD (u v) (ofSample (QuC e) x)) :=
    (QPGLoc.birthOp_eq
      (P := (WT F T.fp γ (ofSample (QuC e) (dilB (P.d.pivot (P.d.group v)) u x))).P)
      (P' := (WT F T.fp γ (smulD (u v) (ofSample (QuC e) x))).P) el hv
      (QPGLoc.b_eq_of rfl el.k_eq) hA hA').symm
  rw [kbG_rowC, kbG_rowC, hloc]
  exact kbHomU_of_runScl hR L e c (bixRec kb) _ (u v) (hu v)

end B

/-! ## 3. Assembly (proved) -/

section Asm
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {sp : ℕ → ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}
  {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ}

/-- **`HomOwnStmt` at `v`'s own core** from (a), the generalized locality and `RunScl`. -/
theorem homOwnStmt_of_gauge (hL : BirthLocHomR T F γ G C dstar L e n c) (hR : ∀ L e c, RunScl T F γ L e c)
    {P : Plan T F γ L e n c C dstar} (hP : AdmP G P) {v : Fin c.rows.length} {bv : PX.FH.BirthRec}
    (hb : CoreOwnAtP G P v bv) (hA : HomGaugeAt T F γ sp P v bv) :
    HomOwnStmt T F γ sp P v (.core bv) := by
  intro x y hxy kb hkb hH
  obtain ⟨hx, hy, u, hu, hyu⟩ := hxy
  refine ⟨u v, hu v, ?_⟩
  rw [hA x y ⟨hx, hy, u, hu, hyu⟩ kb hkb hH, hyu]
  exact kbG_dil hL hR hP hb u hu x hkb hH

/-- **A free own witness**: `HomOwn` is empty, `HomOwnStmt` holds. -/
theorem homOwnStmt_free {P : Plan T F γ L e n c C dstar} (v : Fin c.rows.length) (s : ℤ) :
    HomOwnStmt T F γ sp P v (.free s) := by
  intro _ _ _ _ _ hH
  exact hH.elim

/-- **`HomOwnStmt` from the frozen statement (a)** with its hypotheses. -/
theorem homOwnStmt_of (hA : HomGaugeStmt T F γ sp G C dstar L e n c)
    (hL : BirthLocHomR T F γ G C dstar L e n c) (hR : ∀ L e c, RunScl T F γ L e c)
    (hD : QPGauge.Canon (F.D L)) (hDs : DScale (F.D L)) {P : Plan T F γ L e n c C dstar} (hP : AdmP G P)
    {v : Fin c.rows.length}
    {bv : PX.FH.BirthRec} (hb : CoreOwnAtP G P v bv)
    (htc : ∀ x ∈ QPGateL.domRGap T F γ L e c, ∀ j < (c.rows.get v).t,
      QRD7.TabCanonG (rowC T F γ sp L e c (c.rows.get v))
        (modeOf (rowC T F γ sp L e c (c.rows.get v)).tst) x j) :
    HomOwnStmt T F γ sp P v (.core bv) :=
  homOwnStmt_of_gauge hL hR hP hb
    (hA hD hDs P hP v bv hb htc (fun u hu x _ hkb hH => kbG_dil hL hR hP hb u hu x hkb hH))

end Asm

end QRGLHom
