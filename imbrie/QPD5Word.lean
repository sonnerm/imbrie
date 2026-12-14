import imbrie.QPD5
import imbrie.QPD8bLater
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QPRLKey

/-! # QPD5Word · D5, step 2: volumes and diameters of pending extents against their grades

Roadmap item D5 (`QA_ROADMAP.md`). Log: `QP_D5_log.md`.

The residual of `QPD5` is a diameter bound for the low nonzero pending extents of the own local state. Here:

* **Volume suffices** (`lowDiam_of_vol`): every pending extent of a run state is an interval of sites (GF's
  roster, `RosterSt.pendBk`, `Partition.phys_interval`), so a volume bound `|phys base| ≤ V` gives the diameter
  bound `≤ V` (`le_of_interval`). `LowVol`, `LowVolC` (the residual in volume form at the canonical witnesses),
  `pendIv_zOwn`, **`canonLowC_of_lowVol`**.
* **The pass on accepted shells** (any state, any primitives, any refusal; `FC.cpassC`'s ledger):
  - `acc_vol`: an accepted shell has physical volume `≤ C_ph · tGrade` (the length screen `Weak.Accepted`);
  - `shells_vol`: the shells of a word together, `≤ C_ph · Σ tGrade`;
  - `len_mul_le`: a word of `m` shells has `m · min (a_k, a′_k) ≤ Σ tGrade` (QPD8b's `tGrade_ge_acc`);
  - **`qExt_vol`**: a `Q`-word's extent has volume `≤ |phys (base of its seed)| + C_ph (qGrade − grade of seed)`;
  - **`qLen_le`**: a `Q`-word of grade `< g` on a seed of grade `p` has `m · min (a_k, a′_k) < g − p` shells:
    the length of a `Q`-word is bounded by its grade (the mechanism of `QULrMech` yields only grades growing with
    the length);
  - `zExt_vol`, `wBook_vol`: the same volume bound for `Z`-words and word bookings on their seed's booking. -/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open ImbrieModel PX PX.PW PX.RS

namespace QPD5
open QPT1Price QPRLT1 QPRLK

/-! ## 1. Volume gives diameter on intervals -/

section Vol
variable {L : ℕ}

/-- **On an interval of at most `V` sites, two points are at most `V` apart.** -/
theorem le_of_interval {S : Finset (Fin L)} (hS : PKOutputs.IsInterval S) {V : ℕ} (hV : S.card ≤ V)
    {y y' : Fin L} (hy : y ∈ S) (hy' : y' ∈ S) : (y.val : ℤ) ≤ y'.val + V := by
  by_contra hc
  rw [not_le] at hc
  have hle : y' ≤ y := by rw [Fin.le_iff_val_le_val]; omega
  have hsub : Finset.Icc y' y ⊆ S := fun z hz => by
    rw [Finset.mem_Icc] at hz
    exact hS y' y z hy' hy hz.1 hz.2
  have h1 := Finset.card_le_card hsub
  rw [Fin.card_Icc] at h1
  omega

/-- **The low pending extents have at most `V` sites.** -/
def LowVol (P : PX.Params) (Z : GState L) (V : ℕ) : Prop :=
  ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < P.b Z.st.k → (Z.st.pend.entry q).op ≠ 0 →
    (Z.st.part.phys (Z.st.pend.entry q).base).card ≤ V

/-- **Volume gives diameter** when the extents are intervals. -/
theorem lowDiam_of_vol {P : PX.Params} {Z : GState L} {V : ℕ}
    (hiv : ∀ q, PKOutputs.IsInterval (Z.st.part.phys (Z.st.pend.entry q).base)) (h : LowVol P Z V) :
    LowDiam P Z V := fun q hg h0 _ hy _ hy' => le_of_interval (hiv q) (h q hg h0) hy hy'

end Vol

section Star
variable {P : DisorderLaw} {γ : ℝ}

/-- **The pending extents of the own local state are intervals** (GF's roster after the pass, `pendBk`). -/
theorem pendIv_zOwn (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''} {ω : Disorder}
    {H : I1Hist.Hist} {μ : ℤ → Bool} {j k : ℕ}
    (hW : RowWit (QPD4.F3s P) QUConst.qStar.par1 γ L e r.1 ω H μ j) (hk : k < j + 1) :
    ∀ q, PKOutputs.IsInterval
      ((QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k).st.part.phys
        ((QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω)
          k).st.pend.entry q).base) := by
  rw [QUDom.zOwn_eq]
  have hM := QUSur.runM_loc (QPD4.legal3 hγ) hW ((QPD4.F3s P).D L) (QPT2Moment.sample (coords e) ω) k
    (by omega)
  exact fun q => Partition.phys_interval _ (hM.rosterZ.st.pendBk q)

/-- **The residual of D5 in volume form (named, open)**: at every canonical witness and clock `k < j`, every
nonzero pending record of grade `< b` of the own local state after the pass of clock `k` has an extent of at most
`4000 b` sites (`b = a_{k+2}`). -/
def LowVolC (P : DisorderLaw) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey'') : Prop :=
  ∀ (ω : Disorder) (H : I1Hist.Hist) (μ : ℤ → Bool) (j : ℕ),
    QPD4.CanonWit P γ L e r.1 ω H μ j → ∀ k < j,
      LowVol ((QPD4.F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω)))
        (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k)
        (4000 * ((QPD4.F3s P).Pr γ (ofBox e (QPT2Moment.sample (coords e) ω))).b
          (QCDom.zOwn (QPD4.F3s P) QUConst.qStar.par1 γ L e r (QPT2Moment.sample (coords e) ω) k).st.k)

theorem lowDiamC_of_lowVol (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''}
    (h : LowVolC P γ L e r) : LowDiamC P γ L e r := fun ω H μ j hw k hk =>
  lowDiam_of_vol (pendIv_zOwn hγ hw.1 (Nat.lt_succ_of_lt hk)) (h ω H μ j hw k hk)

/-- **D5 reduced to a volume bound: `CanonLowC` from `LowVolC`.** -/
theorem canonLowC_of_lowVol (hγ : (QPD4.F3s P).InRange γ) {L : ℕ} {e : CD.Key} {r : RowKey''}
    (h : LowVolC P γ L e r) : QPD4.CanonLowC P γ L e r :=
  canonLowC_of_lowDiam hγ (lowDiamC_of_lowVol hγ h)

end Star

/-! ## 2. The pass: volumes and lengths of words against their grades -/

section Pass
variable {L : ℕ} (P : PX.Params) (X : State L) (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)

/-- **An accepted shell has physical volume `≤ C_ph · tGrade`** (the length screen of W6ᶜ). -/
theorem acc_vol (t : FC.AccIx P X π lng) :
    ((X.part.phys (Weak.tBook X t.1.1 t.1.2)).card : ℝ) ≤ P.Cph * Weak.tGrade P X t.1.1 t.1.2 := by
  obtain ⟨⟨i, s⟩, ht⟩ := t
  have ht' := ht
  unfold FC.accSet at ht'
  obtain ⟨i', -, hm⟩ := Finset.mem_biUnion.1 ht'
  obtain ⟨s', hs', he⟩ := Finset.mem_image.1 hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact (Finset.mem_filter.1 hs').2

/-- **The shells of a word together have physical volume `≤ C_ph · Σ tGrade`.** -/
theorem shells_vol {m : ℕ} (w : Fin m → FC.AccIx P X π lng) :
    ((X.part.phys (Finset.univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2)).card : ℝ) ≤
      P.Cph * ∑ i, (Weak.tGrade P X (w i).1.1 (w i).1.2 : ℝ) := by
  have e : X.part.phys (Finset.univ.biUnion fun i => Weak.tBook X (w i).1.1 (w i).1.2) =
      Finset.univ.biUnion fun i => X.part.phys (Weak.tBook X (w i).1.1 (w i).1.2) := by
    unfold Partition.phys
    exact Finset.biUnion_biUnion _ _ _
  rw [e, Finset.mul_sum]
  calc ((Finset.univ.biUnion fun i => X.part.phys (Weak.tBook X (w i).1.1 (w i).1.2)).card : ℝ)
      ≤ ((∑ i, (X.part.phys (Weak.tBook X (w i).1.1 (w i).1.2)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ = ∑ i, ((X.part.phys (Weak.tBook X (w i).1.1 (w i).1.2)).card : ℝ) := by push_cast; rfl
    _ ≤ _ := Finset.sum_le_sum fun i _ => acc_vol P X π lng (w i)

/-- **A word of `m` shells has `m · min (a_k, a′_k) ≤ Σ tGrade`.** -/
theorem len_mul_le {m : ℕ} (w : Fin m → FC.AccIx P X π lng) :
    m * min (P.a X.k) (P.ashell X.k) ≤ ∑ i, Weak.tGrade P X (w i).1.1 (w i).1.2 := by
  calc m * min (P.a X.k) (P.ashell X.k) = ∑ _i : Fin m, min (P.a X.k) (P.ashell X.k) := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => QPD8b.tGrade_ge_acc P X π lng (w i)

/-- **The extent of a `Q`-word**: volume `≤` the volume of its seed's extent `+ C_ph (qGrade − grade of seed)`. -/
theorem qExt_vol (w : FC.QWord P X π lng) :
    ((X.part.phys (FC.qExt P X π lng w)).card : ℝ) ≤
      (X.part.phys (X.pend.entry w.2.1.1).base).card +
        P.Cph * ((FC.qGrade P X π lng w : ℝ) - (X.pend.entry w.2.1.1).grade) := by
  have hg : (FC.qGrade P X π lng w : ℝ) - (X.pend.entry w.2.1.1).grade =
      ∑ i, (Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2 : ℝ) := by
    unfold FC.qGrade; push_cast; ring
  rw [hg]
  unfold FC.qExt FC.qShellBook
  rw [Partition.phys_union]
  calc ((X.part.phys (X.pend.entry w.2.1.1).base ∪
        X.part.phys (Finset.univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)).card : ℝ)
      ≤ ((X.part.phys (X.pend.entry w.2.1.1).base).card +
        (X.part.phys (Finset.univ.biUnion fun i =>
          Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)).card : ℕ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := by push_cast; linarith [shells_vol P X π lng w.2.1.2]

/-- **The length of a `Q`-word is bounded by its grade**: a `Q`-word of grade `< g` on a seed of grade `p` has
`m · min (a_k, a′_k) + p < g`. -/
theorem qLen_le (w : FC.QWord P X π lng) {g : ℕ} (hg : FC.qGrade P X π lng w < g) :
    w.1 * min (P.a X.k) (P.ashell X.k) + (X.pend.entry w.2.1.1).grade < g := by
  have h := len_mul_le P X π lng w.2.1.2
  unfold FC.qGrade at hg
  omega

/-- **The extent of a `Z`-word**: volume `≤ |phys (base of the seed)| + C_ph Σ tGrade`. -/
theorem zExt_vol (w : FC.ZWord P X π lng) :
    ((X.part.phys (FC.zExt P X π lng w)).card : ℝ) ≤
      (X.part.phys (Weak.base X w.2.1.1.1)).card +
        P.Cph * ((FC.zGrade P X π lng w : ℝ) - (X.ord.entry w.2.1.1.1).grade) := by
  have hg : (FC.zGrade P X π lng w : ℝ) - (X.ord.entry w.2.1.1.1).grade =
      ∑ i, (Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2 : ℝ) := by
    unfold FC.zGrade; push_cast; ring
  rw [hg]
  unfold FC.zExt
  rw [Partition.phys_union]
  calc ((X.part.phys (Weak.base X w.2.1.1.1) ∪
        X.part.phys (Finset.univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)).card : ℝ)
      ≤ ((X.part.phys (Weak.base X w.2.1.1.1)).card +
        (X.part.phys (Finset.univ.biUnion fun i =>
          Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)).card : ℕ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := by push_cast; linarith [shells_vol P X π lng w.2.1.2]

/-- **The booking of a word** (`R`- and ordinary words): volume `≤ |phys (seed booking)| + C_ph Σ tGrade`. -/
theorem wBook_vol (w : FC.Word P X π lng) :
    ((X.part.phys (FC.wBook P X π lng w)).card : ℝ) ≤
      (X.part.phys (FC.sBook P X π lng w.2.1.1)).card +
        P.Cph * ((FC.wGrade P X π lng w : ℝ) - (X.ord.entry w.2.1.1.1.1).grade) := by
  have hg : (FC.wGrade P X π lng w : ℝ) - (X.ord.entry w.2.1.1.1.1).grade =
      ∑ i, (Weak.tGrade P X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2 : ℝ) := by
    unfold FC.wGrade; push_cast; ring
  rw [hg]
  unfold FC.wBook
  rw [Partition.phys_union]
  calc ((X.part.phys (FC.sBook P X π lng w.2.1.1) ∪
        X.part.phys (Finset.univ.biUnion fun i => Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)).card : ℝ)
      ≤ ((X.part.phys (FC.sBook P X π lng w.2.1.1)).card +
        (X.part.phys (Finset.univ.biUnion fun i =>
          Weak.tBook X (w.2.1.2 i).1.1 (w.2.1.2 i).1.2)).card : ℕ) := by
        exact_mod_cast Finset.card_union_le _ _
    _ ≤ _ := by push_cast; linarith [shells_vol P X π lng w.2.1.2]

end Pass

end QPD5
