import imbrie.QPFRow
import imbrie.QPBXTCCertPL
import imbrie.QPMR2
import imbrie.QPRun
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPBXTCStopRule
import imbrie.QUO2aRun
import imbrie.QUO2aStmt
import imbrie.QPDRA2Ext
import imbrie.QPBXTCCert

/-! # QPFRowII · the Type II instance of the generic formal row

Round of 2026-12-08 (log `QP_FROW_log.md`). The Type II row `rowII T F γ L e c h` of a kept row `h` of a
class `c` at the key `e`: filter parameters `T.fp`, sample `ofSample (QuC e)`, mask `maskFn (Qu e) c`,
history `c.hist`, clock `h.t`, labels `lab h.z h.I`, `lab h.z' h.I`, box `AII`, domain `domR`, tested births
the births of `c.piv`.

* `val_rowII`: the generic row value IS the kept-row function `rowVal` (needs `T.ϑ = T.fp.ϑ`, through
  `QPMR2.frun_eq_runT`; the sample needs no transport: the generic row takes `ofSample (QuC e)` itself as
  its embedding, and Type I's `ofBox e` is `ofSample (CD.box e)` by definition).
* The route of our ladder from generic data (`GenII`: a `RouteG` per kept row and weights `J`, `M`, `N`;
  births re-indexed by the bijection `bixRec : Bix ≃ BirthRec`): `toRouteII`, and the instance theorems
  `gaugeR_of_G`, `sensR_of_G`, `endR_of_G`, `prodR_of_G`, `frozenR_of_G` (direction: generic ⇒ ours).
* `linesPairP_of_G`: the repaired DR-LINES (`QPBXTCCertP.LinesPairStmtP`) from `FreeCoefR`, `CoreLeadR` and
  the generic statements at the Type II rows (one frame space `Frm L` per volume: our `RouteII` fixes the
  frame space for all volumes, so the route is built per volume, `RtOf`).
* The test: `domGated_rowII` (`D_c` tests the gate of every tested birth: proved); with A8 (`A8G`, Type II
  only) the generic gap test (`testGap_rowII_of_A8`).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPBXTCStop QUO2aRun QUO2a QPDRA2
  QPBXTCCertP QPBXTCCert

namespace QPFRow

/-! ## 1. Births as `Bix` and as `BirthRec` -/

/-- **The two indexings of a birth** (`(k, (C, B, S))` and `⟨k, C, B, S⟩`). -/
def bixRec : Bix ≃ PX.FH.BirthRec where
  toFun b := ⟨b.1, b.2.1, b.2.2.1, b.2.2.2⟩
  invFun r := (r.k, r.C, r.B, r.S)
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## 2. The row -/

/-- **The Type II formal row** of the kept row `h` of the class `c` at the key `e`. -/
abbrev rowII (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) (h : KRow) :
    FormalRow where
  F := F
  par' := T.fp
  γ := γ
  L := L
  κ := crd (QuC e)
  emb := ofSample (QuC e)
  mask := maskFn (Qu e) c
  hist := c.hist
  clock := h.t
  u := lab h.z h.I
  u' := lab h.z' h.I
  box := AII (F.n γ).τ0 e c
  dom := domR T F γ L e c
  tst := fun b => bixRec b ∈ c.piv

section Row
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

/-- The run of the row value is the class's formal run `frun` (`QPMR2.frun_eq_runT`, `wRunR_own`). -/
theorem runG_own_rowII (hϑ : T.ϑ = T.fp.ϑ) (h : KRow) (x : crd (QuC e) → ℝ) (N : ℕ) :
    runG (rowII T F γ L e c h) (ownG _ x) (fun _ _ => false) x N =
      frun T F γ L (Qu e) c (ofSample (QuC e) x) N := by
  rw [runG_own, QPMR2.frun_eq_runT T hϑ]
  rfl

/-- **The generic row value at `rowII` is the kept-row function.** -/
theorem val_rowII (hϑ : T.ϑ = T.fp.ϑ) (h : KRow) (x : crd (QuC e) → ℝ) :
    val (rowII T F γ L e c h) x = rowVal T F γ L (Qu e) c h (ofSample (QuC e) x) := by
  unfold val FeG
  rw [runG_own_rowII hϑ]
  rfl

/-- **`D_c` tests the gate of every tested birth** (the births of `c.piv`). -/
theorem domGated_rowII (hϑ : T.ϑ = T.fp.ϑ) (h : KRow) : DomGated (rowII T F γ L e c h) := by
  intro x hx b _ hb
  have hg := hx.2.2 (bixRec b) hb
  unfold GateG
  rw [runG_own_rowII hϑ]
  exact hg

/-- **The generic gap test at `rowII` from A8** (the plan's gate-to-gap lemma, Type II only). -/
theorem testGap_rowII_of_A8 (hϑ : T.ϑ = T.fp.ϑ) (h : KRow) {cG : ℝ} (hA8 : A8G (rowII T F γ L e c h) cG) :
    TestGapG (rowII T F γ L e c h) cG :=
  testGap_of_A8 _ (domGated_rowII hϑ h) hA8

end Row

/-! ## 3. Our route from generic data -/

/-- **Generic route data of a record**: a route per kept row, weights `J`, moduli `M`, products `N`. -/
structure GenII (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) where
  rt : (h : KRow) → RouteG (rowII T F γ L e c h)
  J : KRow → Bix → (crd (QuC e) → ℝ) → ℝ
  M : KRow → Bix → (crd (QuC e) → ℝ) → crd (QuC e) → ℝ
  N : KRow → Bix → crd (QuC e) → ℝ

section Route
variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {c : T2Class}

/-- **Our `RouteII` from generic data** (frames `Frm L`; `Ψ = Φ − lead`; births re-indexed by `bixRec`). -/
def toRouteII (Λp : LeadProv) (g : GenII T F γ L e c) : RouteII (Frm L) e where
  Ix h _ := (IxG (g.rt h)).map bixRec.toEmbedding
  Ψ h o x p := PhiR (g.rt h) x (fun b => p (bixRec b)) - OwnW.lead Λp L e c h o x
  π h x y b := piR (g.rt h) x y (bixRec.symm b)
  J h _ b y := g.J h (bixRec.symm b) y
  M h b y k := g.M h (bixRec.symm b) y k
  N h _ b k := g.N h (bixRec.symm b) k

/-- The route of every key and class at the volume `L` (our ladder fixes one frame space for all volumes;
`RouteII` at another volume is never read by a record of volume `L`). -/
def RtOf (Λp : LeadProv) (Gd : (e : CD.Key) → ℕ → (c : T2Class) → GenII T F γ L e c) :
    (L' : ℕ) → (e : CD.Key) → ℕ → T2Class → RouteII (Frm L) e :=
  fun _ e n c => toRouteII Λp (Gd e n c)

/-- **Route B at the Type II rows**: every kept row freezes the births of `c.piv` (gated in `D_c`), with
canonical tables there; comparison providers `pv h`. -/
def genIIB (pv : (h : KRow) → (crd (QuC e) → ℝ) → Prov L) (J : KRow → Bix → (crd (QuC e) → ℝ) → ℝ)
    (M : KRow → Bix → (crd (QuC e) → ℝ) → crd (QuC e) → ℝ) (N : KRow → Bix → crd (QuC e) → ℝ) :
    GenII T F γ L e c :=
  ⟨fun h => routeBG (rowII T F γ L e c h) (pv h), J, M, N⟩

/-- Route B's frozen births at a Type II row: the pivot births of the class before the row's clock. -/
theorem mem_IxG_genIIB (pv : (h : KRow) → (crd (QuC e) → ℝ) → Prov L)
    (J : KRow → Bix → (crd (QuC e) → ℝ) → ℝ) (M : KRow → Bix → (crd (QuC e) → ℝ) → crd (QuC e) → ℝ)
    (N : KRow → Bix → crd (QuC e) → ℝ) (h : KRow) (b : Bix) :
    b ∈ IxG ((genIIB (T := T) (F := F) (γ := γ) (c := c) pv J M N).rt h) ↔
      b.1 < h.t ∧ b.2 ∈ I1OpRun.birthsAt c.hist b.1 ∧ bixRec b ∈ c.piv := by
  rw [genIIB, mem_IxG_routeB, mem_bixG]
  exact and_assoc

variable (Λp : LeadProv) (g : GenII T F γ L e c)

theorem psi_pi (h : KRow) (o : OwnW) (x y z : crd (QuC e) → ℝ) :
    (toRouteII Λp g).Ψ h o z ((toRouteII Λp g).π h x y) =
      PhiR (g.rt h) z (piR (g.rt h) x y) - OwnW.lead Λp L e c h o z := by
  simp only [toRouteII, Equiv.symm_apply_apply]

theorem pi_bixRec (h : KRow) (x y : crd (QuC e) → ℝ) (b : Bix) :
    (toRouteII Λp g).π h x y (bixRec b) = piR (g.rt h) x y b := by
  simp only [toRouteII, Equiv.symm_apply_apply]

theorem sum_Ix (h : KRow) (o : OwnW) (f : PX.FH.BirthRec → ℝ) :
    ∑ b ∈ (toRouteII Λp g).Ix h o, f b = ∑ b ∈ IxG (g.rt h), f (bixRec b) := by
  simp only [toRouteII, Finset.sum_map, Equiv.coe_toEmbedding]

theorem mem_Ix {h : KRow} {o : OwnW} {b : PX.FH.BirthRec} (hb : b ∈ (toRouteII Λp g).Ix h o) :
    ∃ b' ∈ IxG (g.rt h), bixRec b' = b := by
  obtain ⟨a, ha, hab⟩ := Finset.mem_map.1 hb
  exact ⟨a, ha, hab⟩

end Route

/-! ## 4. The instance theorems: generic ⇒ ours -/

section Inst
variable {T : T2Par} {F : RuleFam} {γ : ℝ} (G : DRGeoP) (Λp : LeadProv) {L : ℕ}
  (Gd : (e : CD.Key) → ℕ → (c : T2Class) → GenII T F γ L e c) {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **GAUGE from the generic P3b at the Type II rows.** -/
theorem gaugeR_of_G (hϑ : T.ϑ = T.fp.ϑ) (hg : ∀ h ∈ c.rows, GaugeG ((Gd e n c).rt h)) :
    GaugeR T F γ G Λp (RtOf Λp Gd) L e n c := by
  intro h hh o _
  refine ⟨fun x hx => ?_, fun S x hx y hy _ => ?_⟩
  · show remR T F γ Λp L e c h o x = (toRouteII Λp (Gd e n c)).Ψ h o x ((toRouteII Λp (Gd e n c)).π h x x)
    rw [psi_pi]
    unfold remR
    rw [← val_rowII hϑ, basedG (hg h hh) hx hx]
  · show remR T F γ Λp L e c h o y = (toRouteII Λp (Gd e n c)).Ψ h o y ((toRouteII Λp (Gd e n c)).π h x y)
    rw [psi_pi]
    unfold remR
    rw [← val_rowII hϑ, basedG (hg h hh) hx hy]

/-- **SENS from the generic P5 at the Type II rows.** -/
theorem sensR_of_G (hs : ∀ h ∈ c.rows, SensG ((Gd e n c).rt h) ((Gd e n c).J h)) :
    SensR T F γ G (RtOf Λp Gd) L e n c := by
  intro h hh o _
  refine ⟨fun b hb y hy => ?_, fun S x hx y hy hr => ?_⟩
  · obtain ⟨b', hb', rfl⟩ := mem_Ix Λp (Gd e n c) hb
    show 0 ≤ (Gd e n c).J h (bixRec.symm (bixRec b')) y
    rw [Equiv.symm_apply_apply]
    exact (hs h hh).1 b' hb' y hy
  · show |(toRouteII Λp (Gd e n c)).Ψ h o y ((toRouteII Λp (Gd e n c)).π h x y) -
        (toRouteII Λp (Gd e n c)).Ψ h o y ((toRouteII Λp (Gd e n c)).π h x x)| ≤
      ∑ b ∈ (toRouteII Λp (Gd e n c)).Ix h o, (toRouteII Λp (Gd e n c)).J h o b y *
        dist ((toRouteII Λp (Gd e n c)).π h x y b) ((toRouteII Λp (Gd e n c)).π h x x b)
    rw [psi_pi, psi_pi, sum_Ix, sub_sub_sub_cancel_right]
    simp only [pi_bixRec]
    simp only [toRouteII, Equiv.symm_apply_apply]
    exact (hs h hh).2 S x hx y hy hr

/-- **END from the generic P6 at the Type II rows** (ours asks it only where the weight is nonzero). -/
theorem endR_of_G (he : ∀ h ∈ c.rows, EndG ((Gd e n c).rt h) ((Gd e n c).M h)) :
    EndR T F γ G (RtOf Λp Gd) L e n c := by
  intro h hh o _ S x hx y hy hr b hb _
  obtain ⟨b', hb', rfl⟩ := mem_Ix Λp (Gd e n c) hb
  show dist ((toRouteII Λp (Gd e n c)).π h x y (bixRec b')) ((toRouteII Λp (Gd e n c)).π h x x (bixRec b')) ≤
    rho S ((Gd e n c).M h (bixRec.symm (bixRec b')) y) x y
  rw [pi_bixRec, pi_bixRec, Equiv.symm_apply_apply]
  exact (he h hh) S x hx y hy hr b' hb'

/-- **PROD from the generic P7 at the Type II rows.** -/
theorem prodR_of_G (hp : ∀ h ∈ c.rows, ProdG ((Gd e n c).rt h) ((Gd e n c).J h) ((Gd e n c).M h)
      ((Gd e n c).N h)) :
    ProdR T F γ G (RtOf Λp Gd) L e n c := by
  intro h hh o _ b hb y hy k
  obtain ⟨b', hb', rfl⟩ := mem_Ix Λp (Gd e n c) hb
  show (Gd e n c).J h (bixRec.symm (bixRec b')) y * (Gd e n c).M h (bixRec.symm (bixRec b')) y k ≤
    (Gd e n c).N h (bixRec.symm (bixRec b')) k
  rw [Equiv.symm_apply_apply]
  exact (hp h hh) b' hb' y hy k

variable (C : I1BRun.Consts) (dstar : ℝ)

/-- **The generic P4 with the closure at the Type II rows of a record**: for every admissible plan and
own-block witness of row `v`, `FrozenG` at the leading part of the witness on the pivot coordinates of `v`'s
group, and `ClosureG` at the rate of the plan's kinds (`PK.rate`: free, core, `up`, `low`). -/
def FrozenRowsII (n : ℕ) (Gd' : GenII T F γ L e c) : Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (o : OwnW), OwnAt G P v o →
    ∃ βf : crd (QuC e) → ℝ,
      FrozenG (Gd'.rt (c.rows.get v)) (OwnW.lead Λp L e c (c.rows.get v) o)
        (QPDR.piv (P.d.pivot (P.d.group v))) βf ∧
      ClosureG (Gd'.rt (c.rows.get v)) (QPDR.piv (P.d.pivot (P.d.group v))) βf
        (Gd'.N (c.rows.get v)) (fun k => (P.kind v k).rate C dstar)

/-- **FROZEN from the generic P4 and closure at the Type II rows.** -/
theorem frozenR_of_G (hZ : FrozenRowsII G Λp C dstar n (Gd e n c)) :
    FrozenR T F γ G C dstar (RtOf Λp Gd) L e n c := by
  intro P hA v o ho
  obtain ⟨βf, hf, hc⟩ := hZ P hA v o ho
  refine ⟨βf, fun x hx y hy hr => ?_, fun k hk => ?_⟩
  · show |(toRouteII Λp (Gd e n c)).Ψ (c.rows.get v) o y
        ((toRouteII Λp (Gd e n c)).π (c.rows.get v) x x) -
      (toRouteII Λp (Gd e n c)).Ψ (c.rows.get v) o x
        ((toRouteII Λp (Gd e n c)).π (c.rows.get v) x x)| ≤ _
    rw [psi_pi, psi_pi]
    exact hf x hx y hy hr
  · show βf k + ∑ b ∈ (toRouteII Λp (Gd e n c)).Ix (c.rows.get v) o,
        (toRouteII Λp (Gd e n c)).N (c.rows.get v) o b k ≤ _
    rw [sum_Ix]
    simp only [toRouteII, Equiv.symm_apply_apply]
    exact hc k hk

end Inst

/-! ## 5. DR-LINES from the generic statements -/

section Lines
variable {T : T2Par} {F : RuleFam} {γ : ℝ} (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ)
  (Λp : LeadProv) (cut : CutFam F γ)

/-- **The repaired DR-LINES from `FreeCoefR`, `CoreLeadR` and the generic frame route at the Type II rows**
(through `QPBXTCCertP.linesPair_of_parts_rec`, one route per volume). -/
theorem linesPairP_of_G (hϑ : T.ϑ = T.fp.ϑ)
    (Gd : (L : ℕ) → (e : CD.Key) → ℕ → (c : T2Class) → GenII T F γ L e c)
    (hF : AllRec F γ cut (FreeCoefR Λp)) (hC : AllRec F γ cut (CoreLeadR T F γ G C dstar Λp))
    (hG : AllRec F γ cut fun L e n c => ∀ h ∈ c.rows, GaugeG ((Gd L e n c).rt h))
    (hS : AllRec F γ cut fun L e n c => ∀ h ∈ c.rows, SensG ((Gd L e n c).rt h) ((Gd L e n c).J h))
    (hE : AllRec F γ cut fun L e n c => ∀ h ∈ c.rows, EndG ((Gd L e n c).rt h) ((Gd L e n c).M h))
    (hP : AllRec F γ cut fun L e n c => ∀ h ∈ c.rows,
      ProdG ((Gd L e n c).rt h) ((Gd L e n c).J h) ((Gd L e n c).M h) ((Gd L e n c).N h))
    (hZ : AllRec F γ cut fun L e n c => FrozenRowsII G Λp C dstar n (Gd L e n c)) :
    LinesPairStmtP F γ cut T G C dstar := by
  intro L ω j i t hf pv τ hτ hne keep P hA
  exact linesPair_of_parts_rec (RtOf Λp (Gd L)) (hF L ω j i t hf pv τ hτ hne keep)
    (hC L ω j i t hf pv τ hτ hne keep)
    (gaugeR_of_G G Λp (Gd L) hϑ (hG L ω j i t hf pv τ hτ hne keep))
    (sensR_of_G G Λp (Gd L) (hS L ω j i t hf pv τ hτ hne keep))
    (endR_of_G G Λp (Gd L) (hE L ω j i t hf pv τ hτ hne keep))
    (prodR_of_G G Λp (Gd L) (hP L ω j i t hf pv τ hτ hne keep))
    (frozenR_of_G G Λp (Gd L) C dstar (hZ L ω j i t hf pv τ hτ hne keep)) P hA

end Lines

end QPFRow
