import imbrie.QUZxGate
import imbrie.QULrAsg
import imbrie.QUZiLoc
import imbrie.QUZiRun
import imbrie.QUZxRost
import imbrie.QPS3Ctx
import imbrie.QUSvCons
import imbrie.QLRun
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey
import imbrie.QUO2aRun

/-! # QUZxRun · E1 at EVERY point of the row domain; S3's booking clause; consumer (c) `ext`

Block `QUZx` of D2 (`QU_PLAN_COLLAR.md` §4 E3, §5 (c)); log `imbrie/QU_ZX_log.md`.

`QUZi.zc_run_loc` runs E1 on the local run at any input and rule from four per-clock inputs `ClockOpen`.
At a point `x ∈ Dr` and the run's own rule `F.D L`, all four come from data at the witness sample only:
`gs` from E3 (`QUZx.gs_dom`), `gate` from the domain's own test (`QUZx.gateOne_dom`), `diam`, `recD` by the
roster correspondence (`allDiam_any`, `recD_any`).

* `RowIn` (the per-row inputs: the families and, at the witness sample, E2 item 5 with the reach of atoms,
  the two diameters), **`clockOpen_dom`**, **`zc_run_dom`** (E1 at every `x ∈ Dr`);
* S3's last booking clause: **`asgIn_tst`** (`QPGLoc.AsgIn (clip S)` at the tested births on the local run
  at every `x ∈ Dr''`), **`zoneRun_rowI`** (QPS3's `ZoneRunG` at `rowI`), **`hctx_of_rowIn`** (Dan's
  `hctx`: `SlicesOnGuard` at every tested birth, every `x ∈ Dr''`, every witnessed later-clock row);
* consumer (c): **`extLate_of_rowIn`** (`QPDRL.ExtLateStmt` from `RowIn` at one witness per row and the
  margin "the key's booking lies in `K` at the row clock"). -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QUZx

open MBL ImbrieModel PX PX.PW PX.FH PX.RS PX.RP QLRun
open QPRun QPT1Def QPT1Price QPRLT1 QPRLK QUO2aRun

variable {L : ℕ}

/-- **The per-row inputs of E1 at every point of the domain** (row witness `(ω, H, μ, j)`, clocks
`k < N`): the zone families with `FamZ`, a gate family `Kg ⊇ Km` with QULf's margin, and at the WITNESS
SAMPLE only: the agreement of the two formal runs after the pass on `A k`, the reach of the atoms of
`Km k` in `A k` (E2 item 5), the atom diameter `Dk k` and the selected-record diameter `Dq k`. -/
structure RowIn (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ) (K Km Kg A : ℕ → Finset (Fin L))
    (Dk Dq R : ℕ → ℕ) (N : ℕ) : Prop where
  fam : QUZi.FamZ K Km Dk (QUZi.cellB F) Dq (QUGSep.gk F.par) R
  hN : N ≤ j + 1
  kmg : ∀ k, Km k ⊆ Kg k
  kg1 : ∀ k, Kg (k + 1) ⊆ Kg k
  kgm : QULfGate.GateMarginF F γ L e Kg
  agree : ∀ k < N, LocEq (A k)
    (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H k))
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  reach : ∀ k < N, QULr.ReachAtom (Km k) (A k)
    (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
      (maskL e r) (QPLR.wL e ω) 0 (F.plus L) (decH r.1) k))
  diam : ∀ k < N, QLPass.AllDiam (Dk k)
    (QUGCbStmt.runLD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k).Y
  recD : ∀ k < N, ∀ i ∈ Weak.sel (F.Pr γ (QPLR.wL e ω))
      (QUGCbStmt.runLD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k).Y.st,
    ∀ a ∈ (QUGCbStmt.runLD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k).Y.st.part.phys
      ((QUGCbStmt.runLD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k).Y.st.ord.entry i).book,
    ∀ b ∈ (QUGCbStmt.runLD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k).Y.st.part.phys
      ((QUGCbStmt.runLD F par' γ L e r (F.D L) (QPT2Moment.sample (coords e) ω) k).Y.st.ord.entry i).book,
    b.val ≤ a.val + Dq k

section Dom
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {r : RowKey} {ω : Disorder}
  {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ} {K Km Kg A : ℕ → Finset (Fin L)} {Dk Dq R : ℕ → ℕ} {N : ℕ}

/-- **The four inputs `ClockOpen` of E1 at every point of `Dr`** (rule `F.D L`), clock `k < N`, from the
per-row inputs at the witness sample. -/
theorem clockOpen_dom {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (h : RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N) {x : coords e → ℝ} (hx : x ∈ Dr F par' γ L e r)
    {k : ℕ} (hk : k < N) : QUZi.ClockOpen F par' γ L e r (F.D L) x Km Dk Dq k where
  gs := gs_dom hL hW (by have := h.hN; omega) (h.agree k hk) (h.reach k hk) (F.D L) x
  gate := gateOne_dom hW h.kg1 h.kgm hx k (h.kmg k)
  diam := allDiam_any hL (h.diam k hk) (F.D L) x
  recD := recD_any hL (h.recD k hk) (F.D L) x

/-- **E1 at every point of `Dr`** (`QUZx.zc_run_dom`): the zone bundle `ZC (K k)` along the local run at `x`
(rule `F.D L`), clocks `k ≤ N`, and `ZC (Km k)` after every pass `k < N`, from the per-row inputs at the
witness sample only. -/
theorem zc_run_dom {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r ω H μ j)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (hL0 : 0 < L)
    (h : RowIn F par' γ L e r ω H μ j K Km Kg A Dk Dq R N) {x : coords e → ℝ}
    (hx : x ∈ Dr F par' γ L e r) :
    (∀ k ≤ N, QUZ.ZC (K k) (QUGCbStmt.runLD F par' γ L e r (F.D L) x k)) ∧
      (∀ k < N, QUZ.ZC (Km k) ⟨QUGCdStmt.passD F par' γ L e r (F.D L) x k,
        (QUGCbStmt.runLD F par' γ L e r (F.D L) x k).F,
        (QUGCbStmt.runLD F par' γ L e r (F.D L) x k).gt⟩) :=
  QUZi.zc_run_loc hL hW hamono hL0 (F.D L) x K Km Dk Dq R h.fam h.hN
    (fun _ hk => clockOpen_dom hL hW h hx hk)

end Dom

/-! ## S3: the booking clause at the tested births, every point of `Dr''` -/

section S3
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {e : CD.Key} {n : ℕ} {r : RowKey''}
  {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}

/-- A tested birth of a row with a principal at `x ∈ Dr''` has `B` meeting `Λ` (QULj's `bvol_in`: the key
lies in `Λ` because a principal exists, `QULj.qiv_in_of_prin`). -/
theorem bvol_tst (hL0 : 0 < L) (hW : RowWit F par' γ L e r.1 ω H μ j) {x : coords e → ℝ}
    (hx : x ∈ Dr'' F par' γ L e n r) {b : Bix} (hb : QUO2a.Tst F γ L e r.1 b) :
    (clip L b.2.2.1).Nonempty := by
  obtain ⟨-, i, hi, -⟩ := hx
  obtain ⟨h0, h1⟩ := QULj.qiv_in_of_prin hL0 hi
  obtain ⟨β, hβ, hβk, hq⟩ := I1TAdm.mem_birthsAt.mp hb.1
  have hβ' : β ∈ (H.restrict (Qiv e)).before (j + 1) := by
    rw [← decH_of_rowWit hW]
    exact hβ
  have hbox : (I1WRun.boxS F.bp (F.Pr γ ω) 0 L (β.k + 1) β.S).sites ⊆ resBox e := by
    have h2 := hb.2.2
    rw [hq, hβk] at *
    exact h2
  have := QULj.bvol_in L e r.1 ω H μ j hW h0 h1 β hβ' hbox
  rw [hq]
  exact this

/-- **S3's last booking clause** (`QUZx.asgIn_tst`): at every point `x ∈ Dr''` and every tested birth
`b = (k, (C, B, S))` (`QUO2a.Tst`) of clock `k < j + 1`, the booking clause `QPGLoc.AsgIn (clip S)` on the
local run at `x` after the pass of clock `k`, from E2 item 5 at the witness sample with value box `Km k` and
the geometric input `hSm` (guards of births with box in `Q` lie in `Km`, QULp's `hSm_QULk` at `F3`). -/
theorem asgIn_tst {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hL0 : 0 < L)
    (hW : RowWit F par' γ L e r.1 ω H μ j) {Km A : ℕ → Finset (Fin L)}
    (hSm : ∀ k' (S : PP.Iv), (I1WRun.boxS F.bp (F.P γ) 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ Km k')
    {b : Bix} (hb : QUO2a.Tst F γ L e r.1 b) (hbj : b.1 < j + 1)
    (hagree : LocEq (A b.1)
      (I1JPass.gpassF (F.Pr γ ω) (LR.fRun (F.Pr γ ω) (F.D L) F.par (F.n γ) μ ω 0 (F.plus L) H b.1))
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r.1) (QPLR.wL e ω) 0 (F.plus L) (decH r.1.1) b.1)))
    (hreach : QULr.ReachAtom (Km b.1) (A b.1)
      (I1JPass.gpassF (F.Pr γ (QPLR.wL e ω)) (LR.fRun (F.Pr γ (QPLR.wL e ω)) (F.D L) F.par (F.n γ)
        (maskL e r.1) (QPLR.wL e ω) 0 (F.plus L) (decH r.1.1) b.1)))
    {x : coords e → ℝ} (hx : x ∈ Dr'' F par' γ L e n r) :
    QPGLoc.AsgIn (F.Pr γ (ofBox e x)) (clip L b.2.2.2)
      (QUGCdStmt.passD F par' γ L e r.1 (F.D L) x b.1) b.2.1 b.2.2.1 :=
  (gs_dom hL hW hbj hagree hreach (F.D L) x).asg b.2 hb.1 (bvol_tst hL0 hW hx hb)
    (hSm b.1 b.2.2.2 hb.2.2)

/-- **QPS3's `ZoneRunG` at the Type I row** with zone and value box `Km k` at every point of `Dr''`, from
the per-row inputs `RowIn` at one witness (clocks `< jOf F.par e = N`) and the geometric input `hSm`. -/
theorem zoneRun_rowI {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc) (hW : RowWit F par' γ L e r.1 ω H μ j)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (hL0 : 0 < L) {K Km Kg A : ℕ → Finset (Fin L)}
    {Dk Dq R : ℕ → ℕ} (h : RowIn F par' γ L e r.1 ω H μ j K Km Kg A Dk Dq R (jOf F.par e))
    (hSm : ∀ k' (S : PP.Iv), (I1WRun.boxS F.bp (F.P γ) 0 L (k' + 1) S).sites ⊆ resBox e →
      clip L S ⊆ Km k') :
    QPS3.ZoneRunG (QPFRow.rowI F par' γ L e n r) (fun _ k => Km k) (fun _ k => Km k) where
  zinv := fun x hx k hk => by
    rw [QPFRowGen.zG_rowI]
    exact ((zc_run_dom hL hW hamono hL0 h hx.1).2 k hk).s
  sub := fun _ _ _ _ => le_refl _
  gs := fun x _ k hk => by
    rw [QPFRowGen.zG_rowI]
    have hk' : k < jOf F.par e := hk
    exact gs_dom hL hW (by have := h.hN; omega) (h.agree k hk') (h.reach k hk') (F.D L) x
  tst := fun x hx b hb => by
    have hb' : QUO2a.Tst F γ L e r.1 b := (Finset.mem_filter.1 hb).2
    exact ⟨bvol_tst hL0 hW hx hb', hSm b.1 b.2.2.2 hb'.2.2⟩

end S3

/-- **Dan's `hctx`** (the hypothesis of `QUO2b.endStmt_P6`): `SlicesOnGuard` at every tested birth, every
point of `Dr''`, every witnessed later-clock row, from `RowIn` at one witness per row (clocks
`< jOf F.par e`) and the geometric input `hSm` (QPS3's `hctx_typeI_of_zoneRun` with `zoneRun_rowI`). -/
theorem hctx_of_rowIn {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a)
    (Km : (L : ℕ) → CD.Key → ℕ → RowKey'' → ℕ → Finset (Fin L))
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      0 < L ∧ (∀ k' (S : PP.Iv), (I1WRun.boxS F.bp (F.P γ) 0 L (k' + 1) S).sites ⊆ resBox e →
        clip L S ⊆ Km L e n r k') ∧
      ∃ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ) (K Kg A : ℕ → Finset (Fin L))
        (Dk Dq R : ℕ → ℕ), RowWit F par' γ L e r.1 ω H μ j ∧
          RowIn F par' γ L e r.1 ω H μ j K (Km L e n r) Kg A Dk Dq R (jOf F.par e)) :
    ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      ∀ x ∈ Dr'' F par' γ L e n r, ∀ b ∈ QUO2a.Ix F (QUO2b.routeART F par' γ) L e r,
        QUO2b.SlicesOnGuard F par' γ L e r.1 b.1 b.2 x :=
  QPS3.hctx_typeI_of_zoneRun (fun L e n r _ k => Km L e n r k) (fun L e n r _ k => Km L e n r k)
    fun L e n r hr h0 => by
      obtain ⟨hL0, hSm, ω, H, μ, j, K, Kg, A, Dk, Dq, R, hW, hin⟩ := h L e n r hr h0
      exact zoneRun_rowI hL hW hamono hL0 hin hSm

/-! ## Consumer (c): `ext` -/

section Ext
variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- **The key's booking lies in the principal box of the witness** (`QPLR.PrinRest.prinW` at the witness's
principal, whose booking is the key's `r.2` by `rowBase''`): every witness of a row gives a `RowWit` and
`r.2 ⊆ Kb L e j`. -/
theorem book_sub_of_prinW {Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)} (hP : QPLR.PrinRest F par' γ Kb)
    {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey''} {ω : Disorder} (hω : ω ∈ rowBase'' F par' γ L e n r) :
    ∃ H μ j, RowWit F par' γ L e r.1 ω H μ j ∧ ∀ y : Fin L, ((y : ℕ) : ℤ) ∈ r.2 → y ∈ Kb L e j := by
  obtain ⟨hu, H, μ, hA, hμ, hBt, j, hj, hk, hm, i, hsel, hg, hlo, hhi, hbk, -⟩ := hω
  have hW : RowWit F par' γ L e r.1 ω H μ j := ⟨hu, hA, hμ, hBt, hj, hk, hm⟩
  refine ⟨H, μ, j, hW, fun y hy => ?_⟩
  have hsub := (hP.prinW L e n r.1 ω H μ j hW i ⟨hsel, hg, hlo, hhi⟩).1
  rw [← hbk] at hy
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.1 hy
  have hzy' : z = y := cast_inj L hzy
  rw [← hzy']
  exact hsub (Finset.mem_insert_of_mem hz)

/-- **Consumer (c), `ext`** (`QUZx.extLate_of_rowIn`): `QPDRL.ExtLateStmt` from QUSv's `extLate_of_zinv`
with the zone `K j` of E1 at every point of `Dr''` (`zc_run_dom`), given at every witnessed later-clock
row, at the witnesses of `rowBase''`, the per-row inputs `RowIn` (clocks `< j`) with `Kb L e j ⊆ K j`, and
QPLR's `PrinRest` for the box `Kb` (at QULk's families `QULk.prinRest_ofK`, `Kb = KT … j j`). -/
theorem extLate_of_rowIn {Cc θ0 β' : ℝ} {Kc : Count.Consts}
    (hL : FC.LegalRunHyp (F.P γ) F.par (F.n γ) Cc θ0 β' Kc)
    (hamono : Monotone (PX.FH.FPar.ofReg F.par).a) (hsch : ∀ m, (F.P γ).a m = F.par.a m)
    {Kb : (L : ℕ) → CD.Key → ℕ → Finset (Fin L)} (hP : QPLR.PrinRest F par' γ Kb)
    (h : ∀ L e n (r : RowKey''), (rowBase'' F par' γ L e n r).Nonempty → jOf F.par e ≠ 0 →
      0 < L ∧ ∀ ω ∈ rowBase'' F par' γ L e n r, ∀ H μ j, RowWit F par' γ L e r.1 ω H μ j →
        ∃ (K Km Kg A : ℕ → Finset (Fin L)) (Dk Dq R : ℕ → ℕ),
          RowIn F par' γ L e r.1 ω H μ j K Km Kg A Dk Dq R j ∧ Kb L e j ⊆ K j) :
    QPDRL.ExtLateStmt F par' γ := by
  refine QUSv.extLate_of_zinv fun L e n r hr h0 x hx => ?_
  obtain ⟨hL0, hR⟩ := h L e n r hr h0
  obtain ⟨ω, hω⟩ := hr
  obtain ⟨H, μ, j, hW, hbk⟩ := book_sub_of_prinW hP hω
  obtain ⟨K, Km, Kg, A, Dk, Dq, R, hin, hKb⟩ := hR ω hω H μ j hW
  have hJ : jOf F.par e = j := jOf_eq ((hsch _).symm.trans hW.2.2.2.2.1)
  refine ⟨K j, ?_, fun y hy => hKb (hbk y hy)⟩
  have hz := ((zc_run_dom hL hW hamono hL0 hin hx.1).1 j le_rfl).s
  show QUSv.ZInv (K j) (runL F par' γ L e r.1 x (jOf F.par e)).Y.st
  rw [hJ]
  exact hz

end Ext

end QUZx
