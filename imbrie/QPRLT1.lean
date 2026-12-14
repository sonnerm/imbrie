import imbrie.QPCyl
import imbrie.QPRun
import imbrie.QPT1Def
import imbrie.QPT1PriceCount
import imbrie.QPT1Price
import imbrie.QPT2CatDef
import imbrie.QPRLBox
import imbrie.I1HistLoc

/-! # QPRLT1 · package RL, target 2(a): Lemma RL values for the Type I rows of T1B

Round QA, package **RL**; log `QP_RL_log.md` (the definitions `Dr`, `Fr` below are copied verbatim
at the top of the log: package DR proves `SLRadial.Expands S (Dr …) (Fr …) s` about exactly them).

**The local transition function of a row.** A row key `r = (h, μ_Q, u_Q, v_Q)` of the key `e`
(`QPT1Price.RowKey`) determines, at a local input `x` on the coordinates `coords e` of the collared
box `box e`:
* the local sample `ofBox e x`: the blocks of `box e` from `x`, every other block `(0, 1, 0)`
  (T2A's `QPT2Cat.ofSample`; unit and hard outside: CP2-P (2.1));
* the local history `decH h`: the recorded births (codes `QPT1PriceCount.code`) decoded;
* the local mask `maskL e r`: `μ_Q` on `Q = resBox e`, hard outside `Q`;
* the local formal run `runT F par' γ L (ofBox e x) (maskL e r) (decH h)` (`𝔚` of T1A), at the
  row's clock `j = jOf F.par e`;
* the labels `labL u_Q`, `labL v_Q` (`1` exactly on the recorded sites).

`Fr` is the near-energy difference `𝔈(u_Q) − 𝔈(v_Q)` of the principal of the local run (a selected
record of grade `n` with residual box `Q`; chosen if there are several, `0` if there is none).
`Dr` is the enlarged domain of CP2-P §2.1: unit blocks on `box e`, the hard mask on `Q` equal to
`μ_Q`, and the birth tests (`BirthTestsIn`) of the local run.

**Proved here** (`row'`, `t1Hyp'`): the field `T1Hyp.row` and assembly `T1Hyp` over `Dr'` from
`RLT1Hyp'` and DR's expansion `hexp`. Unused `ordered_iff`, `decH_restrict_of_rowWit`, `RLT1Hyp`,
`mem_window`, `row`, `t1Hyp` were archived to `imbrie_attic/_removed_decls/QPRLT1.lean`. -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.RP QPCyl QPRun QPT1Def

namespace QPRLT1
open QPT1Price QPT1PriceCount

/-! ## The frozen local objects of a row (DR proves `Expands` about `Dr`, `Fr`) -/

/-- The register interval `[a, max a b]`. -/
def ivAB (a b : ℤ) : PP.Iv := ⟨a, max a b, le_max_left _ _⟩

/-- Decoding of `QPT1PriceCount.code` (`decode (code r) = r`, `decode_code`). -/
def decode (c : Code) : PX.FH.BirthRec :=
  ⟨c.1, ivAB (c.2.1 + c.2.2.2.1) (c.2.1 + c.2.2.2.2.1),
    ivAB (c.2.1 + c.2.2.2.2.2.1) (c.2.1 + c.2.2.2.2.2.2), ivAB c.2.1 (c.2.1 + c.2.2.1)⟩

/-- **The order key of a history** (`FH.Hist.Ordered`, Definition 2.1): clock first, then the
waiting interval `C` in endpoint order `(C.lo, C.hi)` (`PP.Iv.lexLE`), as a total preorder. -/
def keyLE (a b : PX.FH.BirthRec) : Bool := decide (a.k < b.k ∨ (a.k = b.k ∧ a.C.lexLE b.C = true))

/-- **The local history of a row**: the recorded births, decoded and sorted by `(k, C.lo, C.hi)`
(stable `List.mergeSort` of the `Finset.toList` order). Changed 2026-12-08 twice (maintainer's
decisions): first from the unsorted `h.toList.map decode` to clock order (EXB gap 2,
`QP_EXB_log.md`), then from clock order to the full order of `FH.Hist.Ordered` (clock, then the
strict endpoint order of `C`; LOCRUN's finding, `QP_LOCRUN_log.md` §5; package QUC,
`QP_QUC_log.md`), so that `decH (locKey Q t H)` IS the restricted witness history as a list
(`decH_locKey`). Use `mem_decH_iff` for membership, `decH_sorted` for the clock order,
`decH_keySorted` for the full order. -/
def decH (h : Finset Code) : I1Hist.Hist :=
  (h.toList.map decode).mergeSort keyLE

theorem keyLE_trans (a b c : PX.FH.BirthRec) (hab : keyLE a b = true) (hbc : keyLE b c = true) :
    keyLE a c = true := by
  simp only [keyLE, PP.Iv.lexLE, decide_eq_true_eq] at *
  omega

theorem keyLE_total (a b : PX.FH.BirthRec) : (keyLE a b || keyLE b a) = true := by
  simp only [keyLE, PP.Iv.lexLE, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- Membership in `decH` is membership in the decoded list (sorting is a permutation). -/
theorem mem_decH_iff {h : Finset Code} {β : PX.FH.BirthRec} :
    β ∈ decH h ↔ β ∈ h.toList.map decode := List.mem_mergeSort

/-- `decH` is sorted by `(k, C.lo, C.hi)`. -/
theorem decH_keySorted (h : Finset Code) : (decH h).Pairwise (fun β β' => keyLE β β' = true) :=
  List.pairwise_mergeSort keyLE_trans keyLE_total (h.toList.map decode)

/-- `decH` is sorted by clock. -/
theorem decH_sorted (h : Finset Code) : (decH h).Pairwise (fun β β' => β.k ≤ β'.k) :=
  (decH_keySorted h).imp fun hab => by
    simp only [keyLE, decide_eq_true_eq] at hab
    omega

/-- **`decH` is determined by its members when they form an ordered history**: if `decH h` has no
repetition and the same members as an `Ordered` history `H'`, then `decH h = H'` as lists. -/
theorem decH_eq_of_mem_iff {h : Finset Code} {H' : I1Hist.Hist} (hO : I1Hist.Ordered H')
    (hnd : (decH h).Nodup) (hmem : ∀ β, β ∈ decH h ↔ β ∈ H') : decH h = H' := by
  have ivEq : ∀ I J : PP.Iv, I.lo = J.lo → I.hi = J.hi → I = J := by
    rintro ⟨a, b, _⟩ ⟨c, d, _⟩ h1 h2
    simp only at h1 h2
    subst h1 h2
    rfl
  have hO' : H'.Pairwise (fun r r' => r.k < r'.k ∨ (r.k = r'.k ∧ r.C.lexLT r'.C = true)) := hO
  have hnd' : H'.Nodup := hO'.imp fun {a b} hab hEq => by
    subst hEq
    simp only [PP.Iv.lexLT, decide_eq_true_eq] at hab
    omega
  have hp : (decH h).Perm H' := (List.perm_ext_iff_of_nodup hnd hnd').2 hmem
  -- distinct keys on `H'`, hence on `decH h`
  have hdk : H'.Pairwise (fun r r' => ¬ (r.k = r'.k ∧ r.C = r'.C)) := hO'.imp fun {a b} hab hk => by
    obtain ⟨h1, h2⟩ := hk
    simp only [h2, PP.Iv.lexLT, decide_eq_true_eq] at hab
    omega
  have hdk' : (decH h).Pairwise (fun r r' => ¬ (r.k = r'.k ∧ r.C = r'.C)) :=
    hp.symm.pairwise hdk fun {a b} hab hk => hab ⟨hk.1.symm, hk.2.symm⟩
  have hs : (decH h).Pairwise
      (fun r r' => r.k < r'.k ∨ (r.k = r'.k ∧ r.C.lexLT r'.C = true)) := by
    refine ((decH_keySorted h).and hdk').imp fun {a b} ⟨hab, hne⟩ => ?_
    simp only [keyLE, PP.Iv.lexLE, decide_eq_true_eq] at hab
    simp only [PP.Iv.lexLT, decide_eq_true_eq]
    have hC : ¬ (a.k = b.k ∧ a.C.lo = b.C.lo ∧ a.C.hi = b.C.hi) := fun ⟨h1, h2, h3⟩ =>
      hne ⟨h1, ivEq _ _ h2 h3⟩
    omega
  refine List.Perm.eq_of_pairwise (fun a b _ _ hab hba => ?_) hs hO' hp
  simp only [PP.Iv.lexLT, decide_eq_true_eq] at hab hba
  exfalso; omega

/-- **The local sample** of an input on the coordinates of `box e`: the blocks of `box e` from `x`,
every other block `(0, 1, 0)`. -/
def ofBox (e : CD.Key) (x : coords e → ℝ) : Disorder := QPT2Cat.ofSample (CD.box e) x

/-- **The local mask** of a row: `μ_Q` on `Q = resBox e`, hard outside `Q`. -/
def maskL (e : CD.Key) (r : RowKey) : ℤ → Bool := fun y => decide (y ∈ r.2.1 ∨ y ∉ resBox e)

/-- The label equal to `1` exactly on the sites of `Z`. -/
def labL {L : ℕ} (Z : Finset ℤ) : Config L := fun i => if (i : ℤ) ∈ Z then 1 else 0

/-- **The local formal run of a row** at the input `x`. -/
def runL (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) : ℕ → I1WRun.WSt L :=
  runT F par' γ L (ofBox e x) (maskL e r) (decH r.1)

/-- A principal of grade `n` with residual box `Q = [lo e + 1, hi e]`, selected in the state `X`
with register `Fr` at the sample `ω`. -/
def IsPrin (F : RuleFam) (γ : ℝ) (ω : Disorder) (e : CD.Key) (n : ℕ) {L : ℕ} (X : State L)
    (Fr : PP.Reg) (i : X.ord.idx) : Prop :=
  i ∈ Weak.sel (F.Pr γ ω) X ∧ (X.ord.entry i).grade = n ∧
    (boxG F.bp (F.Pr γ ω) 0 Fr X i).lo = CD.lo e + 1 ∧ (boxG F.bp (F.Pr γ ω) 0 Fr X i).hi = CD.hi e

/-- **FROZEN. The local transition function `F_r`** of the row `r` (CP2-P (2.2)): the near-energy
difference `𝔈(u_Q) − 𝔈(v_Q)` of the principal of the local run at the row's clock. -/
def Fr (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey)
    (x : coords e → ℝ) : ℝ :=
  if h : ∃ i, IsPrin F γ (ofBox e x) e n (runL F par' γ L e r x (jOf F.par e)).Y.st
      (runL F par' γ L e r x (jOf F.par e)).F i then
    PN.enear (runL F par' γ L e r x (jOf F.par e)).Y.st h.choose (labL r.2.2.1) -
      PN.enear (runL F par' γ L e r x (jOf F.par e)).Y.st h.choose (labL r.2.2.2)
  else 0

/-- **FROZEN. The domain `D_r`** of the row (CP2-P §2.1, enlarged): unit blocks on `box e`, the hard
mask on `Q` equal to `μ_Q`, and the birth tests of the local run inside `Q`. -/
def Dr (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey) :
    Set (coords e → ℝ) :=
  {x | (∀ y ∈ CD.box e, BlockUnit (ofBox e x) y) ∧
    (∀ y ∈ resBox e, (y ∈ r.2.1 ↔ (F.n γ).τ0 ≤ |transverse (ofBox e x) y|)) ∧
    BirthTestsIn F par' γ L (ofBox e x) (maskL e r) (decH r.1) e}

/-! ## Elementary facts -/

theorem ivAB_eq (I : PP.Iv) : ivAB I.lo I.hi = I := by
  obtain ⟨a, b, h⟩ := I
  simp [ivAB, max_eq_right h]

theorem decode_code (b : PX.FH.BirthRec) : decode (code b) = b := by
  obtain ⟨k, C, B, S⟩ := b
  simp only [decode, code, add_sub_cancel, ivAB_eq]

/-- `decH` of a set of codes of births has no repetition. -/
theorem decH_image_nodup (s : Finset PX.FH.BirthRec) : (decH (s.image code)).Nodup := by
  refine (List.nodup_mergeSort).2 ?_
  refine (Finset.nodup_toList _).map_on fun c hc c' hc' hcc => ?_
  obtain ⟨β, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hc)
  obtain ⟨β', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hc')
  rw [decode_code, decode_code] at hcc
  rw [hcc]

/-- **`decH` of a local key is the restricted history, as a list**, when the history is `Ordered`
(the within-clock order of `decH` is that of `FH.Hist.Ordered`). -/
theorem decH_locKey {H : I1Hist.Hist} (hO : I1Hist.Ordered H) (Q : PP.Iv) (t : ℕ) :
    decH (locKey Q t H) = (H.restrict Q).before t := by
  have hO' : I1Hist.Ordered ((H.restrict Q).before t) :=
    (List.Pairwise.filter _ (List.Pairwise.filter _ hO))
  refine decH_eq_of_mem_iff hO' (decH_image_nodup _) fun β => ?_
  rw [mem_decH_iff]
  constructor
  · intro hβ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hβ
    obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hc)
    rw [decode_code]
    exact List.mem_toFinset.1 hβ'
  · intro hβ
    refine List.mem_map.2 ⟨code β, Finset.mem_toList.2 (Finset.mem_image.2
      ⟨β, List.mem_toFinset.2 hβ, rfl⟩), decode_code β⟩

/-- The input on `box e` read off a sample depends only on the blocks of `box e`. -/
theorem sample_congr {e : CD.Key} {ω ω' : Disorder} (h : BlockEq (CD.box e) ω ω') :
    QPT2Moment.sample (coords e) ω = QPT2Moment.sample (coords e) ω' := by
  funext k
  obtain ⟨⟨y, a⟩, hk⟩ := k
  have hy : y ∈ CD.box e := (Finset.mem_product.1 hk).1
  obtain ⟨e1, e2, e3⟩ := h y hy
  simp only [QPT2Moment.sample, QPT2Moment.rd]
  split_ifs <;> assumption

/-- The local sample of a sample's input has the sample's blocks on `box e`. -/
theorem blockEq_ofBox (e : CD.Key) (ω : Disorder) :
    BlockEq (CD.box e) ω (ofBox e (QPT2Moment.sample (coords e) ω)) :=
  QPT2Cat.blockEq_ext (CD.box e) ω

theorem resBox_subset_box (e : CD.Key) : resBox e ⊆ CD.box e := by
  intro y hy
  simp only [resBox, Finset.mem_Icc] at hy
  simp only [CD.box, Finset.mem_Icc]
  omega

/-! ## The hypothesis structure: Lemma RL for the Type I witnesses -/

/-- **A witness of a row** (the clauses of `rowBase` before the principal): unit sample, an `AdmC`
history `H` from the canonical start at `μ`, `ω ∈ 𝔇_μ`, the birth tests inside `Q`, the clock `j`
of the scale, and the row key's history and mask parts. -/
def RowWit (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ) : Prop :=
  AJGood.UnitBox ω ∧
    GF.AdmC par' (WT F par' γ ω) (F.D L) ω 0 (FC.fstartY (F.Pr γ ω) (F.n γ) μ ω 0 L (F.plus L))
      I1Geom.reg0 H ∧
    ω ∈ maskDom (F.n γ) μ ∧ BirthTestsIn F par' γ L ω μ H e ∧
    (F.P γ).a (j + 1) = CD.scale e ∧ locKey (Qiv e) (j + 1) H = r.1 ∧ maskQ e μ = r.2.1

/-- **At a witness, the local history is the witness's restricted history as a list**
(`decH_locKey`; the order of the witness history from `AdmC`, `GF.adm_of_admC`). -/
theorem decH_of_rowWit {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key}
    {r : RowKey} {ω : Disorder} {H : I1Hist.Hist} {μ : ℤ → Bool} {j : ℕ}
    (hW : RowWit F par' γ L e r ω H μ j) : decH r.1 = (H.restrict (Qiv e)).before (j + 1) := by
  rw [← hW.2.2.2.2.2.1]
  exact decH_locKey (GF.adm_of_admC hW.2.1).2 _ _

/-! ## Superseding domain `Dr'` (DR's report: `Expands` fails on `Dr` where there is no principal)

On `Dr`, at an input whose local run has no principal, `Fr = 0`; if `x` and a dilate both lie there,
`Expands` fails for every `s > 0`. `Dr'` adds: the local run has a principal, and all its principals
give the same near-energy difference (so `Fr`, unchanged, does not depend on the choice on `Dr'`). -/

/-- The near-energy difference of a record `i` of the local run (labels `labL u_Q`, `labL v_Q`). -/
def dL (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)
    (x : coords e → ℝ) (i : (runL F par' γ L e r x (jOf F.par e)).Y.st.ord.idx) : ℝ :=
  PN.enear (runL F par' γ L e r x (jOf F.par e)).Y.st i (labL r.2.2.1) -
    PN.enear (runL F par' γ L e r x (jOf F.par e)).Y.st i (labL r.2.2.2)

/-- **FROZEN (supersedes `Dr`). The domain `D'_r`**: `Dr`, a principal exists in the local run, and
all principals have the same `dL`. -/
def Dr' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) :
    Set (coords e → ℝ) :=
  {x | x ∈ Dr F par' γ L e r ∧
    (∃ i, IsPrin F γ (ofBox e x) e n (runL F par' γ L e r x (jOf F.par e)).Y.st
      (runL F par' γ L e r x (jOf F.par e)).F i) ∧
    ∀ i i', IsPrin F γ (ofBox e x) e n (runL F par' γ L e r x (jOf F.par e)).Y.st
        (runL F par' γ L e r x (jOf F.par e)).F i →
      IsPrin F γ (ofBox e x) e n (runL F par' γ L e r x (jOf F.par e)).Y.st
        (runL F par' γ L e r x (jOf F.par e)).F i' →
      dL F par' γ L e r x i = dL F par' γ L e r x i'}

/-- On `Dr'`, `Fr` is the `dL` of every principal. -/
theorem Fr_eq_dL {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ} {L : ℕ} {e : CD.Key} {n : ℕ}
    {r : RowKey} {x : coords e → ℝ} (hx : x ∈ Dr' F par' γ L e n r) {i}
    (hi : IsPrin F γ (ofBox e x) e n (runL F par' γ L e r x (jOf F.par e)).Y.st
      (runL F par' γ L e r x (jOf F.par e)).F i) :
    Fr F par' γ L e n r x = dL F par' γ L e r x i := by
  have hex : ∃ i, IsPrin F γ (ofBox e x) e n (runL F par' γ L e r x (jOf F.par e)).Y.st
      (runL F par' γ L e r x (jOf F.par e)).F i := ⟨i, hi⟩
  unfold Fr
  simp only [hex, ↓reduceDIte]
  exact hx.2.2 _ _ hex.choose_spec hi

/-- **Lemma RL for the Type I rows, against `Dr'`** (supersedes `RLT1Hyp`; same sources). `val'`:
at a witness, the local run has a principal and every principal of it has the witness's
near-energy difference (RL values (iv) with RL's metadata identification of the principal). -/
structure RLT1Hyp' (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) : Prop where
  val' : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist)
    (μ : ℤ → Bool) (j : ℕ), RowWit F par' γ L e r ω H μ j →
    ∀ i, IsPrin F γ ω e n (runT F par' γ L ω μ H j).Y.st (runT F par' γ L ω μ H j).F i →
    ∀ u v : Config L,
      (∀ c ∉ ((runT F par' γ L ω μ H j).Y.st.ord.entry i).book,
        ∀ x ∈ (runT F par' γ L ω μ H j).Y.st.part.cell c, u x = v x) →
      labSet e u = r.2.2.1 → labSet e v = r.2.2.2 →
      (∃ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i') ∧
      ∀ i', IsPrin F γ (ofBox e (QPT2Moment.sample (coords e) ω)) e n
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).Y.st
        (runL F par' γ L e r (QPT2Moment.sample (coords e) ω) (jOf F.par e)).F i' →
        dL F par' γ L e r (QPT2Moment.sample (coords e) ω) i' =
          PN.enear (runT F par' γ L ω μ H j).Y.st i u - PN.enear (runT F par' γ L ω μ H j).Y.st i v
  tests : ∀ (L : ℕ) (e : CD.Key) (r : RowKey) (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool)
    (j : ℕ), RowWit F par' γ L e r ω H μ j →
    BirthTestsIn F par' γ L (ofBox e (QPT2Moment.sample (coords e) ω)) (maskL e r) (decH r.1) e
  meas' : ∀ (L : ℕ) (e : CD.Key) (n : ℕ) (r : RowKey),
    MeasurableSet {x | x ∈ Dr' F par' γ L e n r ∧ |Fr F par' γ L e n r x - 0| ≤ tI F γ n}

variable {F : RuleFam} {par' : I1FRun.Params} {γ : ℝ}

/-- Every witness of a row lies in the local window over `Dr'`. -/
theorem mem_window' (hRL : RLT1Hyp' F par' γ) {L : ℕ} {e : CD.Key} {n : ℕ} {r : RowKey}
    {ω : Disorder} (hω : ω ∈ rowBase F par' γ L e n r) :
    QPT2Moment.sample (coords e) ω ∈
      {x | x ∈ Dr' F par' γ L e n r ∧ |Fr F par' γ L e n r x - 0| ≤ tI F γ n} := by
  obtain ⟨hu, H, μ, hA, hμ, hB, j, hj, hk, hm, i, hi, hg, hlo, hhi, u, v, -, hoff, hlt, hu1, hv1⟩ :=
    hω
  have hW : RowWit F par' γ L e r ω H μ j := ⟨hu, hA, hμ, hB, hj, hk, hm⟩
  obtain ⟨⟨i', hi'⟩, hall⟩ := hRL.val' L e n r ω H μ j hW i ⟨hi, hg, hlo, hhi⟩ u v hoff hu1 hv1
  have hbe := blockEq_ofBox e ω
  have hD : QPT2Moment.sample (coords e) ω ∈ Dr' F par' γ L e n r := by
    refine ⟨⟨fun y hy => ?_, fun y hy => ?_, hRL.tests L e r ω H μ j hW⟩, ⟨i', hi'⟩,
      fun a b ha hb => (hall a ha).trans (hall b hb).symm⟩
    · obtain ⟨e1, e2, e3⟩ := hbe y hy
      have hU := unitBox_blockUnit hu y
      exact ⟨e1 ▸ hU.1, e2 ▸ hU.2.1, e3 ▸ hU.2.2⟩
    · obtain ⟨-, e2, -⟩ := hbe y (resBox_subset_box e hy)
      rw [← e2, ← hm]
      have hμ' : PX.SB.mask (F.n γ) ω = μ := hμ
      simp only [maskQ, Finset.mem_filter, hy, true_and, ← hμ', PX.SB.mask,
        Birth.Stage.hardMask, decide_eq_true_eq]
  refine ⟨hD, ?_⟩
  rw [Fr_eq_dL hD hi', hall i' hi', sub_zero]
  exact hlt.le

/-- **The field `T1Hyp.row`** over the superseding domain `Dr'` (`F_r = Fr` unchanged). -/
theorem row' (hRL : RLT1Hyp' F par' γ) (K : T1Consts)
    (hexp : ∀ L e n (r : RowKey), (rowBase F par' γ L e n r).Nonempty →
      ∃ S : Finset (coords e), S.Nonempty ∧
        SLRadial.Expands S (Dr' F par' γ L e n r) (Fr F par' γ L e n r) (slopeI F K γ n)) :
    ∀ L e n (r : RowKey), (rowBase F par' γ L e n r).Nonempty →
      Nonempty (QPT1PriceRow.RowCert (coords e) (rowEv F par' γ L e n r) (tI F γ n) (slopeI F K γ n)) := by
  intro L e n r hne
  obtain ⟨S, hS, hE⟩ := hexp L e n r hne
  refine ⟨⟨S, hS, Dr' F par' γ L e n r, Fr F par' γ L e n r, hE, hRL.meas' L e n r, ?_⟩⟩
  rintro ω' ⟨ω, hω, hbe⟩
  have hw := mem_window' hRL hω
  rw [sample_congr hbe] at hw
  exact hw

/-- **`T1Hyp` assembled over `Dr'`** (supersedes `t1Hyp`). -/
theorem t1Hyp' {P : DisorderLaw} {C θ0 β' : ℝ} {Kc : Count.Consts}
    (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' Kc)
    (hR1 : 4 / 3 * (3 * F.par.qp + 24 + F.par.G / F.par.qm) ≤ (F.bp.Cinv : ℝ)) {Cseed : ℕ}
    (hS : (F.bp.Cinv : ℝ) + 2 * ((F.bp.Cinv + F.bp.Kcmp + 3 : ℕ) : ℝ) / (F.par.qm - 1) + 2 ≤
      Cseed)
    (K : T1Consts) (hK : K.Cseed = (Cseed : ℝ))
    (sched : ∀ m, (F.P γ).a m = F.par.a m) (hCd : 0 ≤ F.Cdim) (hη : K.η0 < 1)
    (hRL : RLT1Hyp' F par' γ)
    (hexp : ∀ L e n (r : RowKey), (rowBase F par' γ L e n r).Nonempty →
      ∃ S : Finset (coords e), S.Nonempty ∧
        SLRadial.Expands S (Dr' F par' γ L e n r) (Fr F par' γ L e n r) (slopeI F K γ n)) :
    T1Hyp P F par' γ K :=
  ⟨sched, h.valid.ε_pos, hCd, hη, QPRLBox.grade_ge F par' γ,
    QPRLBox.box_le h hR1 hS par' K hK, row' hRL K hexp⟩

end QPRLT1
