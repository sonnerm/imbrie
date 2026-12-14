import imbrie.QUBxGeo
import imbrie.QPRun
import imbrie.QUBxTree
import imbrie.QUBxTreeRun

/-! # QUPortLen · the creation interval of every leaf of the actual trees: `|J_t| ≤ B₀ m_t`

Round QA against upstream (2026-12-07), package **QUPort** (log `imbrie/QU_PORT_log.md`).

**Paper statement** (CP2-T §2, (2.1); BX S10 "`|J_t| ≤ B₀ m_t` for a terminal", TAKEN there): every
opaque leaf of mass `p` has a creation interval of length at most `B₀ p`. It is the geometric input
of the per-leaf port packing CP2-T (7.1) (`QUPortReg.potMass_le_Cport`).

**Proved here** for the actual trees of upstream's canonical run (`QUBxTree.runTrees`), every leaf
`leaf k m c iv` of every ordinary record, pending record and positive atom (`GoodLen`): `iv` is a
nonempty interval of sites (`IvN`) with `|iv| ≤ B₀ m`, where

  `B₀ = (4/3) (30 + G a_1 / q₋ + G / (q₋ β′))`   (`B0`)

(`a_1 = par.a 1`, the register's `G`, `q₋` and the `β′` of `LegalRunHyp`). The leaves are of three
kinds (`QUBxTree`): start records and atoms (`.start`), residuals `R_g` (`.res`), crowded principals
(`.crowd`); tables have mass `0` and are never connectors.

**Route.** One form of Lemma N for every booking of a state with its register (`phys_card_le`,
from upstream's `PP.A3_U` through `RS.PCoh`, as `RP.booking_length_beta`): a booking `Σ` has
`|I(Σ)| ≤ (4/3)(|Σ| + G a_{k+1}/q₋)` before `Strong_k`. Then per leaf kind:
* start (clock `1`, `WFReg par 0`): `|Σ| ≤ 10 s m` cells ((J3), and (P3) with `RegBound` for pending
  bases) and `m ≥ 1` give `(4/3)(30 + G a_1/q₋) m`;
* residual `R_g` of a selected `g`: `|B_g| ≤ 10 s p_g` (`PW.base_card'`), `B_g` a booking
  (`WeakB.base_booking`), `p_g ≥ a_{k+1}`: `(4/3)(30 + G/q₋) p_g`;
* crowded principal: `|Σ_g| ≤ s P_g` (W2ᶜ), `P_g ≥ a′ ≥ β′ a_{k+1}` (`LegalRunHyp.beta`):
  `(4/3)(3 + G/(q₋ β′)) P_g`.
The invariant is carried through the pass (`len_pass`) and the gated step (`len_step`) as in
`QUBxTreeRun.good_run`. Hypotheses: `FC.LegalRunHyp` and the unit box (`len_runTrees`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUBxTree QUBxTreeRun

namespace QUPortLen

open AT

/-! ## Intervals of sites, the leaf predicate -/

/-- A set of naturals is an interval. -/
def IvN (S : Finset ℕ) : Prop := ∀ x ∈ S, ∀ y ∈ S, ∀ z, x ≤ z → z ≤ y → z ∈ S

/-- **A creation interval of a leaf of mass `m`**: a nonempty interval with at most `B m` sites. -/
def LeafOK (B : ℝ) (m : ℕ) (iv : Finset ℕ) : Prop :=
  IvN iv ∧ iv.Nonempty ∧ (iv.card : ℝ) ≤ B * m

/-- **Every leaf of the tree has a bounded creation interval.** -/
def LeafLen (B : ℝ) : AT → Prop
  | leaf _ m _ iv => LeafOK B m iv
  | word _ _ _ _ s g => LeafLen B s ∧ LeafLen B g
  | gnil => True
  | gcons _ _ _ p cs r => LeafLen B p ∧ LeafLen B cs ∧ LeafLen B r
  | cnil => True
  | ccons y r => LeafLen B y ∧ LeafLen B r
  | split _ y => LeafLen B y

/-- **The invariant of the trees of a state**: every ordinary record, pending record and positive
atom has a tree all of whose leaves have bounded creation intervals. -/
structure GoodLen (B : ℝ) {L : ℕ} {Y : GState L} (T : Trees Y) : Prop where
  ord : ∀ i, LeafLen B (T.ord i)
  pend : ∀ q, LeafLen B (T.pend q)
  atom : ∀ j, (Y.st.atom j).IsPos → LeafLen B (T.atom j)

/-! ## Sites of bookings -/

variable {L : ℕ}

theorem ivN_sitesN {X : State L} {Bk : Finset (Fin X.part.n)} (hB : X.part.IsBooking Bk) :
    IvN (sitesN X Bk) := by
  have hI := X.part.phys_interval hB
  intro x hx y hy z hxz hzy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  have hz : z < L := lt_of_le_of_lt hzy b.isLt
  refine Finset.mem_image.2 ⟨⟨z, hz⟩, hI a b ⟨z, hz⟩ ha hb ?_ ?_, rfl⟩
  · exact hxz
  · exact hzy

theorem sitesN_nonempty {X : State L} {Bk : Finset (Fin X.part.n)} (hB : X.part.IsBooking Bk) :
    (sitesN X Bk).Nonempty :=
  (X.part.phys_nonempty hB.1).image _

/-- **Lemma N for a booking of a state with its register** (from `PP.A3_U` through `PCoh`, as in
`RP.booking_length_beta`): before `Strong_k`, `|I(Σ)| ≤ (4/3)(|Σ| + G a_{k+1}/q₋)`. -/
theorem phys_card_le {par : PP.RegParams} {k : ℕ} {R : PP.Reg} {X : State L}
    (hWF : PP.WFReg par k R) (hPC : PCoh X R) (Bk : Finset (Fin X.part.n))
    (hB : X.part.IsBooking Bk) :
    ((X.part.phys Bk).card : ℝ) ≤ 4 / 3 * ((Bk.card : ℝ) + par.G * par.a (k + 1) / par.qm) := by
  have hd := regInv_cells_disjoint (par := par) (k := k + 1) (R := R) hWF
  have hS := X.part.phys_nonempty hB.1
  set S := X.part.phys Bk with hSdef
  have hU := PP.unionOfCells_snap R.cells hd (ivOf S)
  have hq : PP.qcount R.cells (PP.snap R.cells (ivOf S)) ≤ Bk.card := rsI_qcount_le hPC hd hB
  have hlen := PP.A3_U par k R hWF _ hU.1
  have hcard : S.card ≤ (PP.snap R.cells (ivOf S)).len := by
    have h1 : S ⊆ Finset.Icc (S.min' hS) (S.max' hS) := fun x hx =>
      Finset.mem_Icc.2 ⟨S.min'_le x hx, S.le_max' x hx⟩
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Icc] at h2
    have h3 := hU.2
    have hlo := rsI_ivOf_lo hS
    have hhi := rsI_ivOf_hi hS
    have hle : S.min' hS ≤ S.max' hS := S.min'_le _ (S.max'_mem hS)
    have hle' : (S.min' hS).val ≤ (S.max' hS).val := hle
    unfold PP.Iv.len
    obtain ⟨h31, h32⟩ := h3
    omega
  have hq' : (PP.qcount R.cells (PP.snap R.cells (ivOf S)) : ℝ) ≤ Bk.card := by exact_mod_cast hq
  have hcard' : (S.card : ℝ) ≤ (PP.snap R.cells (ivOf S)).len := by exact_mod_cast hcard
  linarith

/-- **The leaf bound from Lemma N**: a booking with `≤ c m` cells, `m ≥ 1`, before `Strong_k`, at a
scale `a_{k+1} ≤ x m` (`x ≥ 0`), has `≤ (4/3)(c + G x / q₋) m` sites. -/
theorem leafOK_of_booking {par : PP.RegParams} {k : ℕ} {R : PP.Reg} {X : State L}
    (hWF : PP.WFReg par k R) (hPC : PCoh X R) (Bk : Finset (Fin X.part.n))
    (hB : X.part.IsBooking Bk) {c : ℕ} {m : ℕ} (hc : Bk.card ≤ c * m) {x : ℝ}
    (hx : (par.a (k + 1) : ℝ) ≤ x * m) :
    LeafOK (4 / 3 * (c + par.G * x / par.qm)) m (sitesN X Bk) := by
  refine ⟨ivN_sitesN hB, sitesN_nonempty hB, ?_⟩
  rw [QUBxGeo.card_sitesN]
  have h1 := phys_card_le hWF hPC Bk hB
  have hG := PP.A5Constants.G_pos par
  have hqm := PP.A5Constants.qm_pos par
  have hc' : (Bk.card : ℝ) ≤ c * m := by exact_mod_cast hc
  have h2 : par.G * par.a (k + 1) / par.qm ≤ par.G * (x * m) / par.qm :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hG.le) hqm.le
  have h3 : 4 / 3 * ((c : ℝ) + par.G * x / par.qm) * m =
      4 / 3 * ((c : ℝ) * m + par.G * (x * m) / par.qm) := by ring
  rw [h3]
  linarith

/-- **The constant `B₀`**: `(4/3)(30 + G a_1/q₋ + G/(q₋ β′))`. -/
def B0 (par : PP.RegParams) (β' : ℝ) : ℝ :=
  4 / 3 * (30 + par.G * par.a 1 / par.qm + par.G / (par.qm * β'))

theorem leafOK_mono {B B' : ℝ} {m : ℕ} {iv : Finset ℕ} (h : LeafOK B m iv) (hB : B ≤ B') :
    LeafOK B' m iv :=
  ⟨h.1, h.2.1, h.2.2.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem le_B0 (par : PP.RegParams) {β' : ℝ} (hβ0 : 0 < β') {c : ℕ} (hc : c ≤ 30) {x : ℝ}
    (hx : x ≤ par.a 1 + 1 / β') : 4 / 3 * ((c : ℝ) + par.G * x / par.qm) ≤ B0 par β' := by
  unfold B0
  have hG := PP.A5Constants.G_pos par
  have hqm := PP.A5Constants.qm_pos par
  have hc' : (c : ℝ) ≤ 30 := by exact_mod_cast hc
  have h1 : par.G * x / par.qm ≤ par.G * (par.a 1 + 1 / β') / par.qm :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hG.le) hqm.le
  have h2 : par.G * (par.a 1 + 1 / β') / par.qm = par.G * par.a 1 / par.qm + par.G / (par.qm * β') := by
    field_simp
  linarith

/-! ## Chains -/

theorem len_gChain {B : ℝ} : ∀ l : List Gen, (∀ g ∈ l, LeafLen B g.pr ∧ LeafLen B g.cs) →
    LeafLen B (gChain l)
  | [], _ => trivial
  | g :: gs, h => ⟨(h g (by simp)).1, (h g (by simp)).2,
      len_gChain gs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem len_cChain {B : ℝ} : ∀ l : List AT, (∀ y ∈ l, LeafLen B y) → LeafLen B (cChain l)
  | [], _ => trivial
  | y :: ys, h => ⟨h y (by simp), len_cChain ys fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-! ## The pass -/

section Pass
variable (P : Params) {Y : GState L} (T : Trees Y) (B : ℝ)

/-- **The facts of one clock that the new leaves of the pass need**: residuals `R_g` of selected
records and crowded principals have bounded creation intervals. -/
structure PassLen : Prop where
  res : ∀ i ∈ Weak.sel P Y.st,
    LeafOK B (Y.st.ord.entry i).grade (sitesN Y.st (Weak.base Y.st i))
  crowd : ∀ i ∈ Weak.sel P Y.st, Weak.Crowded P Y.st i →
    LeafOK B (Weak.reset P Y.st i) (sitesN Y.st (Y.st.ord.entry i).book)

variable {P T B}

theorem len_genOf (h : GoodLen B T) (hp : PassLen P B (Y := Y)) (a : Weak.AccIx P Y.st) :
    LeafLen B (genOf P T a).pr ∧ LeafLen B (genOf P T a).cs := by
  refine ⟨?_, ?_⟩
  · show LeafLen B (prinT P T a.1.1)
    unfold prinT
    split_ifs with hc
    · exact hp.crowd a.1.1 (accIx_sel P a) hc
    · exact h.ord _
  · exact len_cChain _ fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact h.atom j (accIx_conn_pos P a hj)

theorem len_gensOf (h : GoodLen B T) (hp : PassLen P B (Y := Y)) {m : ℕ}
    (w : Fin m → Weak.AccIx P Y.st) : LeafLen B (gensOf P T w) := by
  apply len_gChain
  intro x hx
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact len_genOf h hp a

theorem len_seedT (h : GoodLen B T) (hp : PassLen P B (Y := Y)) (s : Weak.Seed P Y.st) :
    LeafLen B (seedT P T s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact h.ord i
  · exact h.ord i
  · exact h.ord i
  · have hv' : i ∈ Weak.short P Y.st ∧ i ∈ Weak.seeds P Y.st := hv
    exact hp.res i (Finset.mem_filter.1 hv'.1).1
  · exact h.ord i

theorem len_wordT (h : GoodLen B T) (hp : PassLen P B (Y := Y)) (w : Weak.Word P Y.st) :
    LeafLen B (wordT P T w) :=
  ⟨len_seedT h hp _, len_gensOf h hp _⟩

/-- **The invariant through the weak pass.** -/
theorem len_pass (h : GoodLen B T) (hp : PassLen P B (Y := Y)) :
    GoodLen B (passTrees P T) where
  ord := by
    rintro (i | w)
    · exact h.ord i.1
    · exact len_wordT h hp w.1
  pend := by
    rintro ((q | i | w | w) | z)
    · exact h.pend q
    · exact hp.res i.1 i.2
    · exact len_wordT h hp w.1
    · exact ⟨h.pend _, len_gensOf h hp _⟩
    · exact ⟨hp.res z.seed z.seed_sel, len_gensOf h hp _⟩
  atom := by
    rintro (j | i) hj
    · exact h.atom j hj
    · exact h.ord i.1

end Pass

/-! ## The step, the start, the run -/

theorem len_step {B : ℝ} {Z : GState L} (d : GData Z) {T : Trees Z} (h : GoodLen B T) :
    GoodLen B (stepTrees d T) where
  ord := by
    rintro (i | q)
    · exact h.ord i
    · exact h.pend q.1
  pend q := h.pend q.1
  atom := by
    rintro (j | τ) hj
    · exact h.atom j.1 hj
    · obtain ⟨p, x, α, I0, hk⟩ := hj
      exact absurd hk (by simp [GData.out, GData.outSt, StrongData.out])

/-- **The start**: the leaves of the start are its ordinary records, pending records and atoms. -/
theorem len_start {B : ℝ} (Y0 : GState L)
    (ho : ∀ i, LeafOK B (Y0.st.ord.entry i).grade (sitesN Y0.st (Y0.st.ord.entry i).book))
    (hq : ∀ q, LeafOK B (Y0.st.pend.entry q).grade (sitesN Y0.st (Y0.st.pend.entry q).base))
    (ha : ∀ j, (Y0.st.atom j).IsPos →
      LeafOK B (Y0.st.atom j).grade (sitesN Y0.st (Y0.st.atom j).book)) :
    GoodLen B (startTrees Y0) :=
  ⟨ho, hq, ha⟩

section Run
variable (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L) (Y0 : GState L)
  (R0 : PP.Reg)

/-- **The invariant along the rule's (ZN) run**, from the start and the facts of every clock. -/
theorem len_run {B : ℝ} (h0 : GoodLen B (startTrees Y0))
    (hp : ∀ j, PassLen P B (Y := (runStW P par D gate Y0 R0 j).1)) :
    ∀ j, GoodLen B (runTreesW P par D gate Y0 R0 j) := by
  intro j
  induction j with
  | zero => exact h0
  | succ j ih => exact len_step _ (len_pass ih (hp j))

end Run

/-! ## The facts of one clock from the register -/

section Clock
variable {P : Params} {par : PP.RegParams} {ω : Disorder} {o : ℤ} {Y : GState L} {R : PP.Reg}
  {k : ℕ}

theorem s_mul_reset_ge (P : Params) (X : State L) (hs : 1 ≤ P.s) {i : X.ord.idx}
    (hc : Weak.Crowded P X i) : (X.ord.entry i).book.card ≤ P.s * Weak.reset P X i := by
  unfold Weak.reset
  simp only [hc, ↓reduceIte]
  set c := (X.ord.entry i).book.card
  have h1 : c ≤ P.s * ((c + P.s - 1) / P.s) := by
    have := Nat.lt_mul_div_succ (c + P.s - 1) (show 0 < P.s by omega)
    have h2 : P.s * ((c + P.s - 1) / P.s + 1) = P.s * ((c + P.s - 1) / P.s) + P.s := by ring
    omega
  exact h1.trans (Nat.mul_le_mul_left _ (le_max_left _ _))

/-- **The facts of one clock** (before `Strong_k`, PX clock `k + 1`): from `WellFormed`, `PCoh`,
`WFReg par k`, the schedule link and `β′ a_{k+1} ≤ a′_{k+1}`. -/
theorem passLen_of (hP : P.Valid) (hS : Sched P par) (hX : WellFormed P ω o Y.st)
    (hWF : PP.WFReg par k R) (hPC : PCoh Y.st R) (hk : Y.st.k = k + 1) {β' : ℝ} (hβ0 : 0 < β')
    (hβ1 : β' ≤ 1) (hβa : β' * par.a (k + 1) ≤ (P.ashell (k + 1) : ℝ)) :
    PassLen P (B0 par β') (Y := Y) where
  res := by
    intro i hi
    have hb := WeakB.base_booking P ω o hP hX hi
    have hc := PW.base_card' P ω o hP hX i hi
    rw [hS.s] at hc
    have hn : P.a Y.st.k ≤ (Y.st.ord.entry i).grade := (mem_sel P hi).1
    rw [hk, hS.a] at hn
    have hn' : (par.a (k + 1) : ℝ) ≤ (1 / β') * (Y.st.ord.entry i).grade := by
      have : (par.a (k + 1) : ℝ) ≤ (Y.st.ord.entry i).grade := by exact_mod_cast hn
      have h1 : 1 ≤ 1 / β' := by rw [le_div_iff₀ hβ0]; linarith
      have h0 : (0 : ℝ) ≤ (Y.st.ord.entry i).grade := Nat.cast_nonneg _
      nlinarith
    have h := leafOK_of_booking hWF hPC _ hb (c := 10 * PP.sCells) (by simpa using hc) hn'
    refine leafOK_mono h (le_B0 par hβ0 (by simp [PP.sCells]) ?_)
    have : (0 : ℝ) ≤ par.a 1 := Nat.cast_nonneg _
    linarith
  crowd := by
    intro i hi hcr
    have hb := (hX.j2.ord i).2.2
    have hc := s_mul_reset_ge P Y.st (by have := hP.three_le_s; omega) hcr
    rw [hS.s] at hc
    have hn : P.a Y.st.k ≤ (Y.st.ord.entry i).grade := (mem_sel P hi).1
    have hr : P.ashell Y.st.k ≤ Weak.reset P Y.st i := Weak.ashell_le_reset' P Y.st hP hn
    rw [hk] at hr
    have hr' : (P.ashell (k + 1) : ℝ) ≤ Weak.reset P Y.st i := by exact_mod_cast hr
    have hn' : (par.a (k + 1) : ℝ) ≤ (1 / β') * Weak.reset P Y.st i := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hβ0]
      linarith
    have h := leafOK_of_booking hWF hPC _ hb (c := PP.sCells) hc hn'
    refine leafOK_mono h (le_B0 par hβ0 (by simp [PP.sCells]) ?_)
    have : (0 : ℝ) ≤ par.a 1 := Nat.cast_nonneg _
    linarith

/-- The cells of a pending base number at most `10 s p` ((P3) and `RegBound`). -/
theorem base_card_pend (hpw : PendWF P Y) (q : Y.st.pend.idx) :
    (Y.st.pend.entry q).base.card ≤ 10 * P.s * (Y.st.pend.entry q).grade := by
  have h3 := hpw.p3.reach q
  have h4 := hpw.reg (Y.orig q)
  have h5 := hpw.p3.grade q
  have h1 := Finset.card_le_card_sdiff_add_card (s := (Y.st.pend.entry q).base)
    (t := Y.st.part.meeting (Y.ori q).I)
  have e : Y.ori q = Y.geo.origin (Y.orig q) := rfl
  rw [← e] at h4
  have h6 : P.s * (Y.ori q).n ≤ P.s * (Y.st.pend.entry q).grade := Nat.mul_le_mul_left _ h5
  have h7 : 10 * P.s * (Y.ori q).n = 10 * (P.s * (Y.ori q).n) := by ring
  have h8 : 10 * P.s * (Y.st.pend.entry q).grade = 10 * (P.s * (Y.st.pend.entry q).grade) := by ring
  rw [h7] at h4
  rw [h8]
  omega

/-- **The start** (PX clock `1`, `WFReg par 0`): every leaf of the start has a bounded creation
interval. -/
theorem lenStart_of (hS : Sched P par) (hX : WellFormed P ω o Y.st)
    (hpw : PendWF P Y) (hWF : PP.WFReg par 0 R) (hPC : PCoh Y.st R) {β' : ℝ} (hβ0 : 0 < β') :
    GoodLen (B0 par β') (startTrees Y) := by
  have hx : ∀ m : ℕ, 1 ≤ m → (par.a (0 + 1) : ℝ) ≤ (par.a 1 : ℝ) * m := by
    intro m hm
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h0 : (0 : ℝ) ≤ par.a 1 := Nat.cast_nonneg _
    simp only [zero_add]
    nlinarith
  have hle : ∀ c : ℕ, c ≤ 30 →
      4 / 3 * ((c : ℝ) + par.G * (par.a 1 : ℝ) / par.qm) ≤ B0 par β' := by
    intro c hc
    refine le_B0 par hβ0 hc ?_
    have : 0 < 1 / β' := by positivity
    linarith
  refine len_start Y (fun i => ?_) (fun q => ?_) (fun j hj => ?_)
  · have hb := (hX.j2.ord i).2.2
    have hc := hX.j3.ord i
    rw [hS.s] at hc
    exact leafOK_mono (leafOK_of_booking hWF hPC _ hb hc (hx _ (hX.j0.ord i).2.1))
      (hle _ (by simp [PP.sCells]))
  · have hb := (hX.j2.pend q).2.2.2
    have hc := base_card_pend hpw q
    rw [hS.s] at hc
    exact leafOK_mono (leafOK_of_booking hWF hPC _ hb (c := 10 * PP.sCells) (by simpa using hc)
      (hx _ (hX.j0.pend q).2.1)) (hle _ (by simp [PP.sCells]))
  · obtain ⟨p, x, α, I0, hkd⟩ := hj
    have hb := (hX.j2.pos j p x α I0 hkd).2.2.1
    have hc := hX.j3.pos j p x α I0 hkd
    rw [hS.s] at hc
    have hg : (Y.st.atom j).grade = p := by simp [Atom.grade, hkd]
    have hp1 := (hX.j0.pos j p x α I0 hkd).1
    rw [hg]
    exact leafOK_mono (leafOK_of_booking hWF hPC _ hb hc (hx _ hp1)) (hle _ (by simp [PP.sCells]))

end Clock

/-! ## The canonical run -/

section Canon
variable {F : RuleFam} {γ C θ0 β' : ℝ} {K : Count.Consts}

/-- **Every leaf of every actual tree has a creation interval of length `≤ B₀ m`** (CP2-T §2, BX S10)
along upstream's canonical run (`QPRun.RuleFam.runAt`): the trees of the state after `j` steps
satisfy `GoodLen (B0 F.par β′)`. Hypotheses: `FC.LegalRunHyp` and the unit box. -/
theorem len_runTrees (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    GoodLen (B0 F.par β') (runTrees F γ ω L j) := by
  have hV : (F.Pr γ ω).Valid := SH.withRq_valid F.bp h.valid
  have hS : Sched (F.Pr γ ω) F.par := ⟨h.sched.s, h.sched.a⟩
  have hβ1 := h.β'_le
  have hk : ∀ j', (F.runAt γ ω L j').1.st.k = j' + 1 := by
    intro j'
    have := runStW_clock (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
      (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
      (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) j'
    have h1 : (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L)).st.k = 1 := rfl
    rw [h1, Nat.add_comm] at this
    exact this
  refine len_run (F.Pr γ ω) F.par (F.D L) (F.gate γ ω L)
    (I1YDefs.startY (F.Pr γ ω) (F.n γ) ω 0 L F.par (F.plus L))
    (PX.SB.startReg (F.Pr γ ω) (F.n γ) ω 0 L F.par) ?_ (fun j' => ?_) j
  · obtain ⟨hG, hR, hW⟩ := QPFacts.run_inv h hω L 0
    exact lenStart_of hS hG.wf hG.pend hW hR.part h.β'_pos
  · obtain ⟨hG, hR, hW⟩ := QPFacts.run_inv h hω L j'
    exact passLen_of hV hS hG.wf hW hR.part (hk j') h.β'_pos hβ1 (h.beta j')

end Canon

end QUPortLen
