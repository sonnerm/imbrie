import imbrie.QUZp2In
import imbrie.QUZsStep
import imbrie.I1FTens
import imbrie.I1WRun
import imbrie.I1OpRun
import imbrie.I1WPass

/-! # QUZp2Pass · the zone bundle through the completed pass (C5 + C4), C6's interface, C7, one clock

Block `QUZp2` of D2 (`QU_PLAN_COLLAR.md` §4 C5–C7); log `imbrie/QU_ZP2_log.md`.

* **`zc_pass`** (end goal of the block): `ZC Z` of the state before the completed pass `FC.wPassC`, the
  metadata `PassMeta Z` of `QUZp1`, the global bare clause `BareF` and gate one at the records booked in
  the target zone (`GateOne`, C6) give `ZC V` after the pass, for every `V ⊆ zonePassR W.P Z x.Y`. The
  fields `fa`, `tab`, `gap`, `fr` pass by monotonicity (the pass changes no gate, no partition, no
  working table: `PX.DT.wtab_cpassC`); `s` is C4 (`QUZp1`) + C5 (`QUZp2In`); `dg`, `j5` are C5.
* **`zc_clock`** (the one-clock theorem): with `QUZ.zc_wStepC` (QUZs), `ZC Z` before the clock gives
  `ZC (zoneStep V bs)` after `FC.wStepC`; `zc_wRunC_succ` is the same along `FC.wRunC`.
* `bareF_pass`, `bareF_wRunC`: `BareF` through the pass and along the whole completed run (for `StepZ.bare`
  and for `zc_pass`).
* C6's interface: `GateOne V x`, `gateOne_of_miss` (from QULp's form "every core of gate `≠ 1` misses
  `Kg`"), `gateOne_nil` (no core). The witness-sample instance is `QUZp2Gate`.
* **C7** (the formal run): `zf_pass`: `ZInv`, `DiagZ`, `J5Z` at `Z` before the pass with the RULE's
  primitives (`rulePrim`; any refusal) give them at every `V ⊆ zonePassR P Z Y` after it; no gate, no frame
  read. `zf_gpassF` is the formal pass `I1JPass.gpassF`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open Finset

namespace QUZ

open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP I1FTens I1WRun I1OpRun
open I1WPass (Prim rulePrim)

variable {L : ℕ}

/-! ## Generic -/

/-- `OutHyp` is antitone in the new zone. -/
theorem OutHyp.mono {P : Params} {X : State L} {π : Prim X} {Z Z' V : Finset (Fin L)}
    (h : OutHyp P π (Z := Z) (Z' := Z')) (hV : V ⊆ Z') : OutHyp P π (Z := Z) (Z' := V) :=
  { h with
    sub := hV.trans h.sub
    atomOff := fun j hj => (h.atomOff j hj).mono_right hV
    pad := fun i hi hiZ z hz y hy => h.pad i hi hiZ z hz y (hV hy) }

theorem zonePassR_atomOff (P : Params) {Z : Finset (Fin L)} {Y : GState L} (j : Y.st.aIdx)
    (hj : ¬ Y.st.part.phys (Y.st.atom j).book ⊆ Z) :
    Disjoint (Y.st.part.phys (Y.st.atom j).book) (zonePassR P Z Y) := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  have hy2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hy').1).2
  exact hj ((Finset.subset_union_left).trans (hy2 j (Finset.mem_union_left _ hy)))

theorem zonePassR_pad (P : Params) {Z : Finset (Fin L)} {Y : GState L} :
    ∀ i ∈ Weak.sel P Y.st, ¬ Y.st.part.phys (Y.st.ord.entry i).book ⊆ Z →
      ∀ z ∈ Y.st.part.phys (Y.st.ord.entry i).book, ∀ y ∈ zonePassR P Z Y, 1 < Nat.dist z.val y.val :=
  fun i hi hiZ z hz _ hy => (Finset.mem_filter.1 hy).2 i hi hiZ z hz

/-- `BareF` through any pass `cpassC` (bare atoms are carried; promotions are positive). -/
theorem bareF_pass (P : Params) (Y : GState L) (π : Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (hb : BareF Y.st) : BareF (PX.FC.cpassC P Y π lng).st := by
  rintro (j | ⟨i, hi⟩) src hk
  · exact hb j src hk
  · change AtomKind.pos _ _ _ _ = AtomKind.bare src at hk
    cases hk

/-! ## C6: gate one at the records booked in the zone -/

/-- **Gate one in the zone** (C6; `h1` of F4 for every record booked inside `V`). -/
def GateOne (V : Finset (Fin L)) (x : WSt L) : Prop :=
  ∀ i, x.Y.st.part.phys (x.Y.st.ord.entry i).book ⊆ V → ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt,
    (c.1 ∩ x.Y.st.part.phys (x.Y.st.ord.entry i).book).Nonempty → c.2 = 1

/-- **C6 from a miss statement**: if every core of gate `≠ 1` misses `Kg` (QULp's `miss_loc` form), gate
one holds at every zone inside `Kg`. -/
theorem gateOne_of_miss {x : WSt L} {Kg V : Finset (Fin L)}
    (hmiss : ∀ c ∈ I1WPrim.coreUnits (L := L) x.F x.gt, c.2 ≠ 1 → Disjoint c.1 Kg) (hV : V ⊆ Kg) :
    GateOne V x := by
  intro i hi c hc hne
  by_contra h1
  obtain ⟨y, hy⟩ := hne
  exact Finset.disjoint_left.mp (hmiss c hc h1) (Finset.mem_inter.1 hy).1 (hV (hi (Finset.mem_inter.1 hy).2))

/-- With no register core, gate one holds at every zone. -/
theorem gateOne_nil {x : WSt L} (h : x.F.cores = []) (V : Finset (Fin L)) : GateOne V x := by
  intro i _ c hc
  simp [I1WPrim.coreUnits, h] at hc

/-! ## C4 + C5 at the completed pass -/

section Pass
variable (par : I1FRun.Params) (W : WPar) {x : WSt L} {Z V : Finset (Fin L)}

/-- C4's hypotheses at the completed pass (the proof of `QUZ.zout_pass`, as a structure). -/
theorem outHyp_pass (h : ZC Z x) (hm : PassMeta Z x) :
    OutHyp W.P (I1WTRun.compPrimT par W.P x.F x.gt x.Y.st) (Z := Z) (Z' := zonePassR W.P Z x.Y) := by
  have hU : (cellInt Z x.Y.st)ᶜ = Zᶜ := by rw [hm.union]
  refine ⟨h.s, h.dg, h.j5, fun i => ?_, fun i t ht => ?_, fun i t d hd hEC => A_comm par W.P i t hd hEC,
    hm.bk, hm.bare, hm.table, zonePassR_sub W.P Z x.Y, fun j hj => zonePassR_atomOff W.P j hj,
    zonePassR_pad W.P⟩
  · have := gd_out par W.P h hm.reg i
    rwa [hU] at this
  · have := A_out par W.P h ht (hm.bk i) hm.pos
    rwa [hU] at this

/-- C5's hypotheses at the completed pass, target zone `V ⊆ zonePassR W.P Z x.Y`. -/
theorem inHyp_pass (h : ZC Z x) (hm : PassMeta Z x) (hb : BareF x.Y.st)
    (hV : V ⊆ zonePassR W.P Z x.Y) (h1 : GateOne V x) :
    InHyp W.P (I1WTRun.compPrimT par W.P x.F x.gt x.Y.st) (Z := Z) (Z' := V) where
  out := (outHyp_pass par W h hm).mono hV
  bareD j src hk := (hb j src hk).1
  gdIn i hi := by
    have hiZ := hi.trans (hV.trans (zonePassR_sub W.P Z x.Y))
    rw [gd_in par W.P h hm.reg hiZ (h1 i hi)]
    exact ⟨CrowdedRun.diagonal_supported (h.s.ordIn i hiZ), Matrix.isDiag_diagonal _⟩
  AIn i t ht hi := A_in par W.P h ht (hm.bk i) hm.pos hi

/-- **C4 + C5 + C6 ⇒ the zone bundle after the completed pass.** From `ZC Z` before the pass, the
metadata `PassMeta Z` (zone a union of cells, register facts, bookings, bare clause, tables in one cell),
the global bare clause `BareF` and gate one at the records booked in `V`, every zone
`V ⊆ zonePassR W.P Z x.Y` carries `ZC V` after the pass. -/
theorem zc_pass (h : ZC Z x) (hm : PassMeta Z x) (hb : BareF x.Y.st)
    (hV : V ⊆ zonePassR W.P Z x.Y) (h1 : GateOne V x) :
    ZC V ⟨PX.FC.wPassC par W x, x.F, x.gt⟩ := by
  have hsub : V ⊆ Z := hV.trans (zonePassR_sub W.P Z x.Y)
  obtain ⟨hz, hd, hj⟩ := zinv_wstateZ (lng := I1JPass.IsLongF W.P x.Y.st) (inHyp_pass par W h hm hb hV h1)
  refine ⟨hz, h.fa.anti hsub, hd, hj, fun Pc hPc hg => ?_, fun Pc hPc hg => ?_,
    fun c hc => h.fr c (hc.trans hsub)⟩
  · show Loc (clip L Pc.guard) (PX.DT.wtab (PX.FC.wPassC par W x).st (clip L Pc.iv))
    rw [PX.FC.wPassC, PX.DT.wtab_cpassC]
    exact h.tab Pc hPc (hg.trans hsub)
  · have := h.gap Pc hPc (hg.trans hsub)
    show (x.gt Pc.iv).1 ≠ 0 → (x.gt Pc.iv).2 ≠ 0 ∧
      ∀ z z' : Config L, (∀ i, i ∉ clip L Pc.iv → z i = z' i) → z ≠ z' →
        |(x.gt Pc.iv).2| < |(PX.DT.wtab (PX.FC.wPassC par W x).st (clip L Pc.iv) z z).re -
          (PX.DT.wtab (PX.FC.wPassC par W x).st (clip L Pc.iv) z' z').re|
    rw [PX.FC.wPassC, PX.DT.wtab_cpassC]
    exact this

/-- **The plan's shape of C (`ZC (K k) → ZC (Km k)` after the pass)**: the bundle at a box `K` before the
pass gives it at a box `Km` after it, when the `R`-neighbourhood of `Km` lies in `K` with `R` the overhang
of one pass (`box_sub_zonePassR`: atoms of diameter `≤ D`, cells `≤ C`, selected records `≤ Dr + 1` sites;
`D + C ≤ R`, `Dr + 1 + C ≤ R`); the pass is taken at the cellular interior of `K`. -/
theorem zc_pass_box {K Km : Finset (Fin L)} {D C Dr R : ℕ} (h : ZC K x)
    (hm : PassMeta (cellInt K x.Y.st) x) (hb : BareF x.Y.st) (hd : QLPass.AllDiam D x.Y)
    (hcell : ∀ c, ∀ a ∈ x.Y.st.part.cell c, ∀ b ∈ x.Y.st.part.cell c, b.val ≤ a.val + C)
    (hrec : ∀ i ∈ Weak.sel W.P x.Y.st, ∀ a ∈ x.Y.st.part.phys (x.Y.st.ord.entry i).book,
      ∀ b ∈ x.Y.st.part.phys (x.Y.st.ord.entry i).book, b.val ≤ a.val + Dr)
    (hR1 : D + C ≤ R) (hR2 : Dr + 1 + C ≤ R)
    (hreach : ∀ y ∈ Km, ∀ z : Fin L, z.val ≤ y.val + R → y.val ≤ z.val + R → z ∈ K)
    (h1 : GateOne Km x) :
    ZC Km ⟨PX.FC.wPassC par W x, x.F, x.gt⟩ :=
  zc_pass par W h.cellInt hm hb (box_sub_zonePassR W.P hd hcell hrec hR1 hR2 hreach) h1

/-- **The one-clock theorem**: `ZC Z` before the clock, `PassMeta Z`, `BareF`, gate one in `V`
(`V ⊆ zonePassR W.P Z x.Y`) and the step hypotheses `StepZ` at `V` give `ZC (zoneStep V bs)` after the
whole clock `FC.wStepC` (pass, then births). -/
theorem zc_clock (hϑ : par.ϑ = W.ϑ) (D : Diag L) (ω : Disorder) (o : ℤ)
    {bs : List (PP.Iv × PP.Iv × PP.Iv)} (h : ZC Z x) (hm : PassMeta Z x) (hb : BareF x.Y.st)
    (hV : V ⊆ zonePassR W.P Z x.Y) (h1 : GateOne V x)
    (hs : StepZ W.P (cfg W.par x.Y.st.k) V (PX.FC.wPassC par W x) x.F bs) :
    ZC (QUSv.zoneStep V bs) (PX.FC.wStepC par W D ω o bs x) :=
  zc_wStepC par W hϑ D ω o (zc_pass par W h hm hb hV h1) hs

/-- The one-clock theorem along the completed run `FC.wRunC`. -/
theorem zc_wRunC_succ (hϑ : par.ϑ = W.ϑ) (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) (k : ℕ)
    (h : ZC Z (PX.FC.wRunC par W D ω o Y0 F0 H k)) (hm : PassMeta Z (PX.FC.wRunC par W D ω o Y0 F0 H k))
    (hb : BareF (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st)
    (hV : V ⊆ zonePassR W.P Z (PX.FC.wRunC par W D ω o Y0 F0 H k).Y)
    (h1 : GateOne V (PX.FC.wRunC par W D ω o Y0 F0 H k))
    (hs : StepZ W.P (cfg W.par (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.k) V
      (PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k)) (PX.FC.wRunC par W D ω o Y0 F0 H k).F
      (birthsAt H k)) :
    ZC (QUSv.zoneStep V (birthsAt H k)) (PX.FC.wRunC par W D ω o Y0 F0 H (k + 1)) :=
  zc_clock par W hϑ D ω o h hm hb hV h1 hs

/-- **`BareF` along the completed run**, before and after each pass, from the start. -/
theorem bareF_wRunC (D : Diag L) (ω : Disorder) (o : ℤ) (Y0 : GState L) (F0 : PP.Reg)
    (H : I1Hist.Hist) (h0 : BareF Y0.st) :
    ∀ k, BareF (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st ∧
      BareF (PX.FC.wPassC par W (PX.FC.wRunC par W D ω o Y0 F0 H k)).st := by
  intro k
  induction k with
  | zero => exact ⟨h0, bareF_pass W.P _ _ _ h0⟩
  | succ k ih =>
    have h := bareF_step W.P D (cfg W.par (PX.FC.wRunC par W D ω o Y0 F0 H k).Y.st.k)
      (F := (PX.FC.wRunC par W D ω o Y0 F0 H k).F) (bs := birthsAt H k) ih.2
    exact ⟨h, bareF_pass W.P _ _ _ h⟩

end Pass

/-! ## C7: the formal run (the rule's primitives) -/

section Formal
variable (P : Params) {Z V : Finset (Fin L)}

/-- **The metadata of the formal pass** (as `PassMeta`, without the register): zone a union of cells,
consecutive bookings of records, `PosIval`, the bare clause `BareF`, tables inside one cell. -/
structure FormalMeta (Z : Finset (Fin L)) (Y : GState L) : Prop where
  union : cellInt Z Y.st = Z
  bk : ∀ i, Y.st.part.IsBooking (Y.st.ord.entry i).book
  pos : I1MSupp.PosIval Y.st
  bare : BareF Y.st
  table : ∀ j, (Y.st.atom j).IsTable → ∃ c, Y.st.part.phys (Y.st.atom j).book ⊆ Y.st.part.cell c

/-- **C3 for the rule's shell in zone form.** -/
theorem A_suppZ {X : State L} {i : X.ord.idx} {t : ShellIx X.aIdx} (ht : t ∈ Weak.shells X i)
    (hbk : X.part.IsBooking (X.ord.entry i).book) (hc : ∀ j ∈ t.conns, PV.IsIval (X.atom j).book)
    (hF : MFI.SupportedOn (X.part.phys (X.ord.entry i).book ∪ (cellInt Z X)ᶜ) (X.ord.entry i).op) :
    MFI.SupportedOn (X.part.phys (Weak.tBook X i t) ∪ (cellInt Z X)ᶜ) (Weak.A P X i t) := by
  rw [cellInt_compl_eq, ← X.part.phys_union] at hF ⊢
  exact A_suppU P ht hbk hc hF

/-- C5's hypotheses at the rule's primitives (no gate, no frame). -/
theorem inHyp_rule {Y : GState L} (hz : QUSv.ZInv Z Y.st) (hd : DiagZ Z Y.st) (hj : J5Z Z Y.st)
    (hm : FormalMeta Z Y) (hV : V ⊆ zonePassR P Z Y) :
    InHyp P (rulePrim P Y.st) (Z := Z) (Z' := V) := by
  have hU : (cellInt Z Y.st)ᶜ = Zᶜ := by rw [hm.union]
  have hc : ∀ i t, t ∈ Weak.shells Y.st i → ∀ j ∈ t.conns, PV.IsIval (Y.st.atom j).book :=
    fun i t ht j hj => hm.pos j (I1MSupp.conn_meets (hm.bk i) (PX.conns_mem ht hj)).1
  have hO : OutHyp P (rulePrim P Y.st) (Z := Z) (Z' := zonePassR P Z Y) := by
    refine ⟨hz, hd, hj, fun i => CrowdedRun.diagonal_supported (hz.ord i), fun i t ht => ?_,
      fun i t d hd' hEC => PX.ShellA.commute_of_EC hd' (PX.ShellA.EC_A P Y.st i t hEC), hm.bk,
      fun j src hk => (hm.bare j src hk).2, hm.table, zonePassR_sub P Z Y,
      fun j hj' => zonePassR_atomOff P j hj', zonePassR_pad P⟩
    have := A_suppZ P ht (hm.bk i) (hc i t ht) (Z := Z) (by rw [hU]; exact hz.ord i)
    rwa [hU] at this
  exact ⟨hO.mono hV, fun j src hk => (hm.bare j src hk).1,
    fun i hi => ⟨CrowdedRun.diagonal_supported (hz.ordIn i (hi.trans (hV.trans (zonePassR_sub P Z Y)))),
      Matrix.isDiag_diagonal _⟩,
    fun i t ht hi => I1MSupp.A_supp P t (hm.bk i) (hz.ordIn i hi) (hc i t ht)⟩

/-- **C7: the formal pass in zone form** (rule's primitives, any refusal): `ZInv`, `DiagZ`, `J5Z` at `Z`
before the pass give them at every `V ⊆ zonePassR P Z Y` after it. -/
theorem zf_pass {Y : GState L} (lng : Y.st.ord.idx → Prop) (hz : QUSv.ZInv Z Y.st) (hd : DiagZ Z Y.st)
    (hj : J5Z Z Y.st) (hm : FormalMeta Z Y) (hV : V ⊆ zonePassR P Z Y) :
    QUSv.ZInv V (PX.FC.cpassC P Y (rulePrim P Y.st) lng).st ∧
      DiagZ V (PX.FC.cpassC P Y (rulePrim P Y.st) lng).st ∧
      J5Z V (PX.FC.cpassC P Y (rulePrim P Y.st) lng).st :=
  zinv_wstateZ (inHyp_rule P hz hd hj hm hV)

/-- **C7 at the formal pass `I1JPass.gpassF`** (refusal `IsLongF`). -/
theorem zf_gpassF {Y : GState L} (hz : QUSv.ZInv Z Y.st) (hd : DiagZ Z Y.st) (hj : J5Z Z Y.st)
    (hm : FormalMeta Z Y) (hV : V ⊆ zonePassR P Z Y) :
    QUSv.ZInv V (I1JPass.gpassF P Y).st ∧ DiagZ V (I1JPass.gpassF P Y).st ∧
      J5Z V (I1JPass.gpassF P Y).st := by
  have e : I1JPass.gpassF P Y = PX.FC.cpassC P Y (rulePrim P Y.st) (I1JPass.IsLongF P Y.st) :=
    (PX.FC.cpassC_rulePrim P Y _).symm
  rw [e]
  exact zf_pass P _ hz hd hj hm hV

/-- `BareF` through the formal pass. -/
theorem bareF_gpassF {Y : GState L} (hb : BareF Y.st) : BareF (I1JPass.gpassF P Y).st := by
  have e : I1JPass.gpassF P Y = PX.FC.cpassC P Y (rulePrim P Y.st) (I1JPass.IsLongF P Y.st) :=
    (PX.FC.cpassC_rulePrim P Y _).symm
  rw [e]
  exact bareF_pass P Y _ _ hb

end Formal

end QUZ
