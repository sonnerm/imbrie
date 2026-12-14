import imbrie.QRM11N
import imbrie.QRM11W
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPFRowII
import imbrie.QPBXTCCertP
import imbrie.QPBXTCCert
import imbrie.QPT2CatDef
import imbrie.QPBXTCStopRule
import imbrie.I1RLDefs

/-! # QRM11L · M11 items L1 and G1: the two halves of `QRM11.SliceHomR`, at the Disorder level

Round of 2026-12-09, prefix `QRM11L`. Log: `QR_M11L_log.md`. Work order: `QRM11L_workorder.md`. New file;
no existing file edited.

**The row's run at the Disorder level.** `sgap` at a sample `x : crd (QuC e) → ℝ` reads the run of the row only
through the disorder `ofSample (QuC e) x` (filter parameters `T.fp`, mask `maskFn (Qu e) c`, history `c.hist`;
the row `h` enters only through its labels). `startD`, `runD`, `zD`, `KBd` are that run as functions of a
disorder `ω`; `zG_eq`, `birthOp_row_eq`, `sgap_eq` identify them with the row objects (by `rfl` after
`QPFRow.runG_own`).

**One read set for both halves.** `AgreeRd F γ L b ω ω'`: the field, transverse and bond coordinates of every
site of `bbox b` agree, and the left boundary bond `J_{−1}` agrees when `0 ∈ bbox b` (repair R1). It is the
paper's read set of `K_B` (`CP_W10_Locality.md` §4.2: every item of the birth family has creation box inside
`I^{(h_{k−1}+C a+1)}`, two sites inside `Q_B`; block `−1` only when the box is clipped at `0`).
* L1 (`SliceLocOwnR`): two samples agreeing on the (repaired) own block give disorders that satisfy `AgreeRd`
  (`agree_ofSample_own`); so `SliceLocOwnR` follows from Disorder-level locality `KBLocR`
  (`sliceLocOwnR_of_kbLoc`).
* G1 (`SliceGlobR`): `ofSample (t • x)` and `smulD t (ofSample x)` differ only in the transverse coordinates
  OUTSIDE `QuC e` (`ofSample` puts `Γ = 1` there, unscaled). If the pivot boxes lie in `QuC e` (frozen input
  `PivInQuC`, true at actual records by `BoxOK`), they satisfy `AgreeRd` (`agree_smul`). So
  `SliceGlobR` follows from `KBLocR`, Disorder-level homogeneity `KBHomU`, `PivInQuC` and the N1 input
  `QRM11N.ActInLam` (`sliceGlobR_of`).
* `sliceHomR_of_L`: `QRM11.SliceHomR` from `BirthLocOwnR`, `RunScl`, `PivInQuC`, `ActInLam`;
  `allRec_sliceHomR`: the same under `AllRec` (the form `QRM11.geoOpenR_of` consumes).

**Reductions proved here.**
* `kbLoc_of_birthLoc`: `KBLocR` from `BirthLocOwnR` (values-locality `QPGLoc.BirthLoc` of the two runs at
  the birth, the conclusion shape of `QPLR.TwoRuns.birthLoc`), by `QPGLoc.birthOp_eq`.
* `birthOp_scl`: a name correspondence on all of `Λ` (`LocIso univ`) whose values scale by `t` (`ValScale`)
  scales the birth matrix by `t` (the scaled analogue of `QPGLoc.birthOp_eq`).
* `kbHomU_of_runScl`: `KBHomU` from `RunScl` (at every clock, the states after the pass at `ω` and at
  `smulD t ω` are `SclG t`-related).
* `dScale_FX`: the frame rule of `FX` (hence `F3`, `F3g`) is scale invariant (`QRM11W.Dfull_U_smul`).
* Non-vacuity: `sclG_refl` (`SclG 1 Y Y` whenever every pending record has a nonempty origin interval),
  `agreeRd_refl`.

**Frozen (FROZEN, not proved).** `BirthLocOwnR` (L1's run-locality leaf), `RunScl` (G1's run-homogeneity
leaf; hence `KBHomU`), `PivInQuC` (pivot boxes in the class sample). Verdicts: log §0.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT1Def

namespace QRM11L
open QPFRow QPBXTCCertP QPBXTCCert QPT2Cat QPBXTCStop I1RLDefs

/-! ## 1. The row's run as a function of the disorder -/

section Run
variable (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class)

/-- The canonical start of the class's run at the disorder `ω` (mask `maskFn (Qu e) c`). -/
def startD (ω : Disorder) : GState L :=
  FC.fstartY (WT F T.fp γ ω).P (F.n γ) (maskFn (Qu e) c) ω 0 L (F.plus L)

/-- **The class's completed run at the disorder `ω`** (history `c.hist`; the run of every row of the class). -/
def runD (ω : Disorder) (k : ℕ) : I1WRun.WSt L :=
  FC.wRunC T.fp (WT F T.fp γ ω) (F.D L) ω 0 (startD T F γ L e c ω) I1Geom.reg0 c.hist k

/-- The state after the completed pass of clock `k`. -/
def zD (ω : Disorder) (k : ℕ) : GState L := FC.wPassC T.fp (WT F T.fp γ ω) (runD T F γ L e c ω k)

/-- **The birth matrix of `b` at the disorder `ω`.** -/
def KBd (b : PX.FH.BirthRec) (ω : Disorder) : Op L :=
  birthOp (WT F T.fp γ ω).P (zD T F γ L e c ω b.k) b.C b.B

/-- The row's state after the pass is the class's state at the sample's disorder. -/
theorem zG_eq (h : KRow) (x : crd (QuC e) → ℝ) (k : ℕ) :
    zG (rowII T F γ L e c h) x k = zD T F γ L e c (ofSample (QuC e) x) k := by
  unfold QPFRow.zG
  rw [QPFRow.runG_own]
  rfl

theorem birthOp_row_eq (h : KRow) (b : PX.FH.BirthRec) (x : crd (QuC e) → ℝ) :
    birthOp (W (rowII T F γ L e c h) x).P (zG (rowII T F γ L e c h) x b.k) b.C b.B =
      KBd T F γ L e c b (ofSample (QuC e) x) := by
  unfold KBd
  rw [zG_eq]
  rfl

/-- **A slice gap is a function of `K_B` at the sample's disorder.** -/
theorem sgap_eq (h : KRow) (b : PX.FH.BirthRec) (x : crd (QuC e) → ℝ)
    (y : I1FEmb.Cfg (clip L b.S \ clip L b.B)) (a a' : BHFibers.Inside (clip L b.B)) :
    QRM11.sgap T F γ L e c h b x y a a' =
      I1WRun.lam (KBd T F γ L e c b (ofSample (QuC e) x)) (clip L b.B) (clip L b.S) y a -
        I1WRun.lam (KBd T F γ L e c b (ofSample (QuC e) x)) (clip L b.B) (clip L b.S) y a' := by
  unfold QRM11.sgap
  rw [birthOp_row_eq]

end Run

/-! ## 2. The read set and the two comparisons -/

section Read

/-- **The read set of `K_B`** (repaired own block, at the Disorder level): field, transverse and bond of every
site of `bbox b`, and the left boundary bond `J_{−1}` when `0 ∈ bbox b`. -/
def AgreeRd (F : RuleFam) (γ : ℝ) (L : ℕ) (b : PX.FH.BirthRec) (ω ω' : Disorder) : Prop :=
  (∀ z ∈ QUBxRowsRef.bbox F γ L b.k b.S, ω.1 z = ω'.1 z ∧ ω.2.1 z = ω'.2.1 z ∧ ω.2.2 z = ω'.2.2 z) ∧
    ((0 : ℤ) ∈ QUBxRowsRef.bbox F γ L b.k b.S → ω.2.2 (-1) = ω'.2.2 (-1))

theorem agreeRd_refl (F : RuleFam) (γ : ℝ) (L : ℕ) (b : PX.FH.BirthRec) (ω : Disorder) :
    AgreeRd F γ L b ω ω :=
  ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl⟩

/-- The dilation of every coordinate of a disorder. -/
def smulD (t : ℝ) (ω : Disorder) : Disorder :=
  (fun z => t * ω.1 z, fun z => t * ω.2.1 z, fun z => t * ω.2.2 z)

variable {T : T2Par} {F : RuleFam} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ} {c : T2Class}

/-- **Samples agreeing on the repaired own block give disorders agreeing on the read set.** Coordinates of the
read set outside `QuC e` are the fixed values of `ofSample` on both sides. -/
theorem agree_ofSample_own {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {P : Plan T F γ L e n c C dstar}
    {v : Fin c.rows.length} {b : PX.FH.BirthRec} (hb : CoreOwnAtP G P v b) {x x' : crd (QuC e) → ℝ}
    (hx : ∀ k, P.d.pivot (P.d.group v) k = some v → x k = x' k) :
    AgreeRd F γ L b (ofSample (QuC e) x) (ofSample (QuC e) x') := by
  have hown := hb.2.2.2.2.1
  refine ⟨fun z hz => ?_, fun h0 => ?_⟩
  · by_cases hq : z ∈ QuC e
    · have h := fun a : Fin 3 => hx ⟨(z, a), mem_crd hq a⟩ ((hown _).2 (Or.inl hz))
      simp only [ofSample, hq, dite_true]
      exact ⟨h 0, h 1, h 2⟩
    · simp only [ofSample, hq, dite_false, and_self]
  · by_cases hq : (-1 : ℤ) ∈ QuC e
    · have h := hx ⟨((-1 : ℤ), 2), mem_crd hq 2⟩ ((hown _).2 (Or.inr ⟨rfl, h0⟩))
      simp only [ofSample, hq, dite_true]
      exact h
    · simp only [ofSample, hq, dite_false]

/-- **The full dilation of the sample against the dilation of its disorder.** They differ only in the
transverse coordinates off `QuC e`; on the read set they agree when `bbox b ⊆ QuC e`. -/
theorem agree_smul {b : PX.FH.BirthRec} (hB : QUBxRowsRef.bbox F γ L b.k b.S ⊆ QuC e)
    (x : crd (QuC e) → ℝ) (t : ℝ) :
    AgreeRd F γ L b (ofSample (QuC e) (t • x)) (smulD t (ofSample (QuC e) x)) := by
  refine ⟨fun z hz => ?_, fun _ => ?_⟩
  · have hq := hB hz
    simp only [ofSample, smulD, hq, dite_true, Pi.smul_apply, smul_eq_mul, and_self]
  · by_cases hq : (-1 : ℤ) ∈ QuC e
    · simp only [ofSample, smulD, hq, dite_true, Pi.smul_apply, smul_eq_mul]
    · simp only [ofSample, smulD, hq, dite_false, mul_zero]

end Read

/-! ## 3. L1: own-block locality -/

section L1
variable (T : T2Par) (F : RuleFam) (γ : ℝ)

/-- **L1 leaf (FROZEN, not proved): values-locality of the class's run at a safe core own block.** For two
disorders agreeing on the read set of `b`, the states after the completed pass of clock `b.k` are values-local
at the birth (`QPGLoc.BirthLoc`: a name correspondence on a set holding the assigned items, equal values).
Route (log §3): a direct induction on the two COMPLETED runs (same history `c.hist`, same mask), `LocEq` on
boxes shrinking from `clip (bbox b)` by Lemma R's increments. `QPLR.TwoRuns` (through the formal runs) is NOT
enough here: its `PassC.lg` needs gate `1` at every core meeting the box, and the leaf has no domain. True on
paper at the classes of actual records (admissible history, log §1); NOT claimed for an arbitrary class. -/
def BirthLocOwnR (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → ∀ ω ω' : Disorder, AgreeRd F γ L b ω ω' →
      QPGLoc.BirthLoc (WT F T.fp γ ω).P (WT F T.fp γ ω').P (zD T F γ L e c ω b.k) (zD T F γ L e c ω' b.k)
        b.C b.B

/-- **Disorder-level locality of the birth matrix** at a safe core own block. -/
def KBLocR (G : DRGeoP) (C : I1BRun.Consts) (dstar : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (c : T2Class) :
    Prop :=
  ∀ P : Plan T F γ L e n c C dstar, AdmP G P → ∀ (v : Fin c.rows.length) (b : PX.FH.BirthRec),
    CoreOwnAtP G P v b → ∀ ω ω' : Disorder, AgreeRd F γ L b ω ω' →
      KBd T F γ L e c b ω = KBd T F γ L e c b ω'

variable {T F γ}

/-- **`KBLocR` from values-locality** (`QPGLoc.birthOp_eq`). -/
theorem kbLoc_of_birthLoc {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (h : BirthLocOwnR T F γ G C dstar L e n c) : KBLocR T F γ G C dstar L e n c := by
  intro P hP v b hb ω ω' hω
  obtain ⟨K, el, hv, hA, hA'⟩ := h P hP v b hb ω ω' hω
  exact (QPGLoc.birthOp_eq (P := (WT F T.fp γ ω).P) (P' := (WT F T.fp γ ω').P) el hv
    (QPGLoc.b_eq_of rfl el.k_eq) hA hA').symm

/-- **L1: `SliceLocOwnR` from Disorder-level locality.** -/
theorem sliceLocOwnR_of_kbLoc {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (h : KBLocR T F γ G C dstar L e n c) : QRM11W.SliceLocOwnR T F γ G C dstar L e n c := by
  intro P hP v b hb x x' hx y a a'
  rw [sgap_eq, sgap_eq, h P hP v b hb _ _ (agree_ofSample_own hb hx)]

end L1

/-! ## 4. G1: homogeneity of the run -/

section Scl
variable {L : ℕ}

/-- **Values scaled by `t`** under a name correspondence (the scaled analogue of `I1RPVal.ValAgree`). -/
structure ValScale {K : Finset (Fin L)} {Y Y' : GState L} (t : ℝ) (e : LocIso K Y Y') : Prop where
  atom : ∀ x : ASub K Y, (Y'.st.atom (e.ea x).1).op = (t : ℂ) • (Y.st.atom x.1).op
  ord : ∀ i : OSub K Y, (Y'.st.ord.entry (e.eo i).1).op = (t : ℂ) • (Y.st.ord.entry i.1).op
  pend : ∀ q : PSub K Y, (Y'.st.pend.entry (e.ep q).1).op = (t : ℂ) • (Y.st.pend.entry q.1).op

/-- **The scale relation of two states** (what `birthOp_scl` reads): the same names and metadata on all of
`Λ`, every value scaled by `t`, and every nonzero pending record on both sides has a nonempty origin
interval (so that `PSub univ` holds every nonzero pending record). -/
def SclG (t : ℝ) (Y Y' : GState L) : Prop :=
  (∃ e : LocIso Finset.univ Y Y', ValScale t e) ∧
    (∀ q, (Y.st.pend.entry q).op ≠ 0 → (Y.ori q).I.Nonempty) ∧
      ∀ q, (Y'.st.pend.entry q).op ≠ 0 → (Y'.ori q).I.Nonempty

/-- Non-vacuity: a state is `SclG 1`-related to itself when its pending origins are nonempty. -/
theorem sclG_refl (Y : GState L) (hY : ∀ q, (Y.st.pend.entry q).op ≠ 0 → (Y.ori q).I.Nonempty) :
    SclG 1 Y Y :=
  ⟨⟨LocIso.refl _ Y, ⟨fun _ => by simp [LocIso.refl], fun _ => by simp [LocIso.refl],
    fun _ => by simp [LocIso.refl]⟩⟩, hY, hY⟩

section BirthOp
variable {P P' : Params} {Z Z' : GState L} (el : LocIso Finset.univ Z Z') {t : ℝ}

theorem atomSum_scl (hv : ValScale t el) (B : PP.Iv) :
    (∑ j ∈ Finset.univ.filter (fun j => AsgAtom Z' B j), (Z'.st.atom j).op) =
      (t : ℂ) • ∑ j ∈ Finset.univ.filter (fun j => AsgAtom Z B j), (Z.st.atom j).op := by
  rw [Finset.smul_sum]
  symm
  refine Finset.sum_bij' (fun j _ => (el.ea ⟨j, Finset.subset_univ _⟩).1)
    (fun j' _ => (el.ea.symm ⟨j', Finset.subset_univ _⟩).1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (QPGLoc.asgAtom_ea el B _).2 (Finset.mem_filter.1 hj).2⟩
  · intro j' hj'
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    have := (QPGLoc.asgAtom_ea el B (el.ea.symm ⟨j', Finset.subset_univ _⟩)).1
    rw [Equiv.apply_symm_apply] at this
    exact this (Finset.mem_filter.1 hj').2
  · intro j _
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro j' _
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]
  · intro j _
    exact (hv.atom ⟨j, Finset.subset_univ _⟩).symm

theorem pendSum_scl (hv : ValScale t el) (ht : t ≠ 0) (hb : P'.b Z'.st.k = P.b Z.st.k) (C : PP.Iv)
    (hI : ∀ q, (Z.st.pend.entry q).op ≠ 0 → (Z.ori q).I.Nonempty)
    (hI' : ∀ q, (Z'.st.pend.entry q).op ≠ 0 → (Z'.ori q).I.Nonempty) :
    (∑' q, if AsgPend P' Z' C q then (Z'.st.pend.entry q).op else 0) =
      (t : ℂ) • ∑' q, if AsgPend P Z C q then (Z.st.pend.entry q).op else 0 := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  set f : Z.st.pend.idx → Op L := fun q => if AsgPend P Z C q then (Z.st.pend.entry q).op else 0
  set f' : Z'.st.pend.idx → Op L :=
    fun q => if AsgPend P' Z' C q then (Z'.st.pend.entry q).op else 0
  have hs : Function.support f ⊆ {q | AsgPend P Z C q ∧ (Z.st.pend.entry q).op ≠ 0} := by
    intro q hq
    simp only [Function.mem_support, f] at hq
    split_ifs at hq with ha
    · exact ⟨ha, hq⟩
    · exact absurd rfl hq
  have hs' : Function.support f' ⊆ {q | AsgPend P' Z' C q ∧ (Z'.st.pend.entry q).op ≠ 0} := by
    intro q hq
    simp only [Function.mem_support, f'] at hq
    split_ifs at hq with ha
    · exact ⟨ha, hq⟩
    · exact absurd rfl hq
  rw [← tsum_subtype_eq_of_support_subset hs, ← tsum_subtype_eq_of_support_subset hs',
    ← tsum_const_smul'']
  let E := restrictEquiv el.ep
    (U := fun q => AsgPend P Z C q ∧ (Z.st.pend.entry q).op ≠ 0)
    (U' := fun q => AsgPend P' Z' C q ∧ (Z'.st.pend.entry q).op ≠ 0)
    (fun q hq => ⟨Finset.subset_univ _, hI q hq.2⟩) (fun q hq => ⟨Finset.subset_univ _, hI' q hq.2⟩)
    (fun q => by
      rw [QPGLoc.asgPend_ep el hb C q, hv.pend q, smul_ne_zero_iff_right ht'])
  refine (Equiv.tsum_eq E (fun q => f' q.1)).symm.trans ?_
  refine tsum_congr fun q => ?_
  show f' (E q).1 = (t : ℂ) • f q.1
  have hE : (E q).1 = (el.ep ⟨q.1, Finset.subset_univ _, hI q.1 q.2.2⟩).1 := restrictEquiv_apply _ _ _ _ q
  simp only [f, f', hE, QPGLoc.asgPend_ep el hb C, hv.pend]
  split_ifs <;> simp

/-- **A scaled name correspondence on `Λ` scales the birth matrix.** -/
theorem birthOp_scl (hv : ValScale t el) (ht : t ≠ 0) (hb : P'.b Z'.st.k = P.b Z.st.k) (C B : PP.Iv)
    (hI : ∀ q, (Z.st.pend.entry q).op ≠ 0 → (Z.ori q).I.Nonempty)
    (hI' : ∀ q, (Z'.st.pend.entry q).op ≠ 0 → (Z'.ori q).I.Nonempty) :
    birthOp P' Z' C B = (t : ℂ) • birthOp P Z C B := by
  unfold birthOp
  rw [atomSum_scl el hv B, pendSum_scl el hv ht hb C hI hI', smul_add]

end BirthOp

end Scl

section G1
variable (T : T2Par) (F : RuleFam) (γ : ℝ)

/-- **G1 leaf (FROZEN, not proved): the class's run is homogeneous of degree one.** At every clock, the
states after the completed pass at `ω` and at `smulD t ω` are `SclG t`-related. True on paper at every
`T`, `F` whose frame rule is scale invariant (`dScale_FX`), every history and every disorder (log §2: every
operation has degree 0 or 1; no comparison against an absolute constant). Route: induction on `FC.wRunC`
with a stronger private invariant (frames `X.S`, `X.U` equal; gates `(χ, g) ↦ (χ, t g)`; register equal;
tables' `ρ` scaled), per operation: start (`Prefix.run`, `fstartY`), pass (`compPrimT`, `cpassC`, `IsLongF`),
step (`opStep`, `sRot` via `Dfull_U_smul`, `setGates`). -/
def RunScl (L : ℕ) (e : CD.Key) (c : T2Class) : Prop :=
  ∀ (ω : Disorder) (t : ℝ), 0 < t → ∀ k, SclG t (zD T F γ L e c ω k) (zD T F γ L e c (smulD t ω) k)

/-- **Disorder-level homogeneity of the birth matrix** (every volume, key, class and birth record). -/
def KBHomU : Prop :=
  ∀ (L : ℕ) (e : CD.Key) (c : T2Class) (b : PX.FH.BirthRec) (ω : Disorder) (t : ℝ), 0 < t →
    KBd T F γ L e c b (smulD t ω) = (t : ℂ) • KBd T F γ L e c b ω

variable {T F γ}

/-- **`KBHomU` from the run-homogeneity leaf.** -/
theorem kbHomU_of_runScl (h : ∀ L e c, RunScl T F γ L e c) : KBHomU T F γ := by
  intro L e c b ω t ht
  obtain ⟨⟨el, hv⟩, hI, hI'⟩ := h L e c ω t ht b.k
  exact birthOp_scl el hv ht.ne' (QPGLoc.b_eq_of rfl el.k_eq) b.C b.B hI hI'

/-- **FROZEN input (class level, as `QRM11N.ActInLam`): the pivot boxes lie in the class sample.** True at
actual records by `QUBxRowsRef.BoxOK` (`bbox ⊆ Qu e ⊆ QuC e`; `QPCodex.pivBoxW_F3`); the bridge from `c.piv`
to the classifier's pivots is not checked. -/
def PivInQuC (F : RuleFam) (γ : ℝ) (L : ℕ) (e : CD.Key) (c : T2Class) : Prop :=
  ∀ b ∈ c.piv, QUBxRowsRef.bbox F γ L b.k b.S ⊆ QuC e

/-- **G1: `SliceGlobR` from locality, homogeneity, the pivot boxes and N1's input.** -/
theorem sliceGlobR_of {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (hK : KBLocR T F γ G C dstar L e n c) (hH : KBHomU T F γ) (hB : PivInQuC F γ L e c)
    (hA : QRM11N.ActInLam L c) : QRM11W.SliceGlobR T F γ G C dstar L e n c := by
  intro P hP v b hb
  refine ⟨QRM11N.n1_nonempty hA P hP v b hb, fun x t ht y a a' => ?_⟩
  refine QRM11W.sgap_of_smul T F γ e c (c.rows.get v) b x (t • x) ht ?_ y a a'
  rw [birthOp_row_eq, birthOp_row_eq, hK P hP v b hb _ _ (agree_smul (hB b hb.1) x t), hH L e c b _ t ht]

/-- **`SliceHomR` (W1) from the L1 and G1 leaves.** -/
theorem sliceHomR_of_L {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {c : T2Class} (hL : BirthLocOwnR T F γ G C dstar L e n c) (hR : ∀ L e c, RunScl T F γ L e c)
    (hB : PivInQuC F γ L e c) (hA : QRM11N.ActInLam L c) : QRM11.SliceHomR T F γ G C dstar L e n c :=
  QRM11W.sliceHomR_of_locGlob (sliceLocOwnR_of_kbLoc (kbLoc_of_birthLoc hL))
    (sliceGlobR_of (kbLoc_of_birthLoc hL) (kbHomU_of_runScl hR) hB hA)

/-- **At the actual records** (the form `QRM11.geoOpenR_of` / `geoOpenRg_of` consume): `AllRec SliceHomR` from
the record-level leaves and the universal run homogeneity. -/
theorem allRec_sliceHomR {G : DRGeoP} {C : I1BRun.Consts} {dstar : ℝ} {cut : CutFam F γ}
    (hL : AllRec F γ cut (BirthLocOwnR T F γ G C dstar)) (hR : ∀ L e c, RunScl T F γ L e c)
    (hB : AllRec F γ cut (fun L e _ c => PivInQuC F γ L e c))
    (hA : AllRec F γ cut (fun L _ _ c => QRM11N.ActInLam L c)) :
    AllRec F γ cut (QRM11.SliceHomR T F γ G C dstar) :=
  fun L ω j i t hf pv τ hτ hl keep =>
    sliceHomR_of_L (hL L ω j i t hf pv τ hτ hl keep) hR (hB L ω j i t hf pv τ hτ hl keep)
      (hA L ω j i t hf pv τ hτ hl keep)

end G1

/-! ## 5. The frame rule of the family is scale invariant -/

/-- A frame rule is scale invariant: the frame of `u • A` is the frame of `A`, `u > 0`, on every block. -/
def DScale {L : ℕ} (D : Diag L) : Prop :=
  ∀ (Q : Finset (Fin L)) (A : BHFibers.Block Q) (u : ℝ), 0 < u → (D.U Q ((u : ℂ) • A)).val = (D.U Q A).val

/-- **`FX` (hence `F3 P q`, `F3g Crec P q`) uses `Dfull`, which is scale invariant.** -/
theorem dScale_FX (ρ0 : NNReal) (εx : ℝ) (L : ℕ) : DScale ((QXFinal.FX ρ0 εx).D L) :=
  fun _ A _ hu => QRM11W.Dfull_U_smul A hu

end QRM11L
