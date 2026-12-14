import imbrie.QPD8Rest
import imbrie.QPD8Ring
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun

/-! # QPD8bLater · the grade floor of `LaterTableItems` on the filtered Type I run (D8, second round, task 2)

`QPD8.laterTableItems_of_zinv` reduced `QCRouteC.LaterTableItems` to a grade floor. Here the floor is an
invariant of the FILTERED run (`QPFRowRing.wRunF`, option (e), Type I filtered too: commit `a0ff7aaf`), and
`LaterTableItems` follows from it with `moved := False`, for EVERY table of the step (not only later ones).

**The invariant** `SFloor K m X`: every pending record of `X` is supported off the block `K` (so it is
blind to two labels that agree off `K`) or has grade `≥ m`. A zero record is supported anywhere, so the filter's
zeros satisfy it for free.

* `sFloor_cpassC` (pass): new pending records (residuals `rRec`, `R`-words, `Q`-words, `Z`-words) have grade
  `≥ min (a_k, a′_k)` (`newGrade_ge`), old ones are kept: the floor survives with `m ≤ min (a_k, a′_k)`.
  Inputs checked: `tGrade ≥ a_k` is FALSE in general (crowded shells pay `P_g ≥ a′_k = ⌊β a_k⌋`, which is `< a_k`
  at `F3`: `kc = 1`, `β = 39/40`); what holds and suffices is `tGrade ≥ min (a_k, a′_k)` (`tGrade_ge_acc`).
* `sFloor_setPend` / `sFloor_zeroBad` (filter): zeroing keeps the floor.
* `sFloor_out` (any later step): carried records are conjugated by the step's total rotation; under `CarryOff`
  (the rotation keeps operators supported off `K` there; `carryOff_of_supp`: implied by the rotation being
  supported off `K`, the opIn-type fact O8 at births whose blocks miss `K`) the floor survives.
* `sFloor_out_birth` (the core's own step): on the filtered state (bad records zero), with the pending supports
  in zone form (O7, `ZInv.pend`), the core's birth in the filter's list, and `m ≤ b_k`, EVERY surviving pending
  record satisfies the floor: off the block, or of grade `≥ b_k`, or bad (zero), or assigned (gone).
  Input checked: `b_k ≥ a_k` is `a_{k+1} ≥ a_k` (`a_le_b`, monotone schedule).
* `sFloor_wRunF` (the run): from the core's clock to any later clock, under named per-clock hypotheses.
* `laterTableItems_of_sFloor`, **`laterTableItems_wRunF`**: `LaterTableItems … m (fun _ => False)` at the
  filtered pre-birth state of every later clock.
* `floor_PT`: at `F3`'s schedule (`PT ε`: `aT`, `β = 39/40`, `kc = 1`), `a_{k₀} ≤ min (a_k, a′_k)` for every
  `k > k₀`: the floor `m = a_{k₀}` survives every later pass. `ashell_lt_a_PT`: the floor `m = a_{k+1}`
  (= `b_k`, the grade floor of the `highPos` split of `QUCore.feR_sub_lam_highPos`) is NOT carried by this
  route at `F3` (crowded shells pay `a′_{k+1} < a_{k+1}`).

Witnesses: `carryOff_one` (the trivial rotation), `sFloor_of_noPend` (a state without pending records),
`toy_sFloor` (the floor at a state with a nonzero-index pending record of grade below the floor, supported off
`K`); `zeroing_zeroBad` (the filter of option (e) is a zeroing filter). The per-clock hypotheses of
`sFloor_wRunF` on the actual run (O7 at the core's clock, O8 later) are D2's (`QP_D8_log.md` §5).
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators
open MBL Matrix ImbrieModel PX PX.PW PX.RS PX.RP

namespace QPD8b
open I1OpStep I1OpRun I1WRun QUO2aRun

variable {L : ℕ}

/-! ## 0. Supports -/

theorem supp_zero (S : Finset (Fin L)) : MFI.SupportedOn S (0 : Op L) :=
  fun _ _ _ => Commute.zero_right _

theorem supp_one (S : Finset (Fin L)) : MFI.SupportedOn S (1 : Op L) :=
  fun _ _ _ => Commute.one_right _

theorem supp_mul {S : Finset (Fin L)} {A B : Op L} (hA : MFI.SupportedOn S A)
    (hB : MFI.SupportedOn S B) : MFI.SupportedOn S (A * B) :=
  fun j hj P => (hA j hj P).mul_right (hB j hj P)

theorem supp_star {S : Finset (Fin L)} {A : Op L} (hA : MFI.SupportedOn S A) :
    MFI.SupportedOn S (star A) := by
  intro j hj P
  have h := congrArg star (hA j hj (star P)).eq
  rw [star_mul, star_mul, MFI.star_siteOp, star_star] at h
  exact h.symm

theorem supp_mono {S T : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) (hST : S ⊆ T) :
    MFI.SupportedOn T A := fun j hj P => h j (fun hs => hj (hST hs)) P

/-! ## 1. The invariant -/

/-- **The grade floor**: every pending record is supported off `K` or has grade `≥ m`. -/
def SFloor (K : Finset (Fin L)) (m : ℕ) (X : State L) : Prop :=
  ∀ q : X.pend.idx, MFI.SupportedOn Kᶜ (X.pend.entry q).op ∨ m ≤ (X.pend.entry q).grade

/-- Witness: a state without pending records satisfies the floor. -/
theorem sFloor_of_noPend (K : Finset (Fin L)) (m : ℕ) (X : State L) (h : IsEmpty X.pend.idx) :
    SFloor K m X := fun q => isEmptyElim q

/-- **The floor gives `LaterTableItems` with `moved := False`**, for every table of the step: a record
supported off `K` is blind to labels agreeing off `K`. -/
theorem laterTableItems_of_sFloor (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (τ : TIx L bs) {u v : Config L} {K : Finset (Fin L)}
    {m : ℕ} (huv : ∀ x, x ∉ K → u x = v x) (h : SFloor K m Z.st) :
    QCRouteC.LaterTableItems P Z R' bs t τ u v m (fun _ => False) := by
  intro q _ hr
  rcases h q with hs | hg
  · exact absurd (QCDesc.blind_of_supported hs fun x hx => huv x (Finset.mem_compl.1 hx)) hr
  · exact Or.inl hg

/-! ## 2. Grades of the records a pass creates -/

section Grades
variable (P : PX.Params) (X : State L)

theorem a_le_of_sel {i : X.ord.idx} (hi : i ∈ Weak.sel P X) : P.a X.k ≤ (X.ord.entry i).grade := by
  unfold Weak.sel at hi
  split_ifs at hi with h
  · exact ((Set.Finite.mem_toFinset h).1 hi).1
  · exact absurd hi (Finset.notMem_empty _)

/-- **The paid grade of a selected record is at least `min (a_k, a′_k)`.** -/
theorem min_le_reset {i : X.ord.idx} (hi : i ∈ Weak.sel P X) :
    min (P.a X.k) (P.ashell X.k) ≤ Weak.reset P X i := by
  by_cases hc : Weak.Crowded P X i
  · exact (min_le_right _ _).trans (Weak.ashell_le_reset P X hc)
  · rw [Weak.reset_of_not_crowded P X hc]
    exact (min_le_left _ _).trans (a_le_of_sel P X hi)

variable (π : I1WPass.Prim X) (lng : X.ord.idx → Prop)

/-- **An accepted shell term has grade `≥ min (a_k, a′_k)`** (the record of the shell is short, hence
selected). NOT `≥ a_k`: a crowded shell pays `P_g`, which can be `a′_k = ⌊β a_k⌋ < a_k`. -/
theorem tGrade_ge_acc (t : FC.AccIx P X π lng) :
    min (P.a X.k) (P.ashell X.k) ≤ Weak.tGrade P X t.1.1 t.1.2 := by
  obtain ⟨⟨i, s⟩, ht⟩ := t
  have ht' := ht
  unfold FC.accSet at ht'
  obtain ⟨i', hi', hm⟩ := Finset.mem_biUnion.1 ht'
  obtain ⟨s', -, he⟩ := Finset.mem_image.1 hm
  have hi : i = i' := (Prod.mk.inj he).1.symm
  subst hi
  exact (min_le_reset P X (Finset.mem_filter.1 hi').1).trans (Weak.reset_le_tGrade P X _ _)

theorem le_sum_tGrade {m : ℕ} (hm : 1 ≤ m) (w : Fin m → FC.AccIx P X π lng) :
    min (P.a X.k) (P.ashell X.k) ≤ ∑ i, Weak.tGrade P X (w i).1.1 (w i).1.2 :=
  (tGrade_ge_acc P X π lng (w ⟨0, hm⟩)).trans
    (Finset.single_le_sum (f := fun i => Weak.tGrade P X (w i).1.1 (w i).1.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

/-- **Every pending record created by the completed pass has grade `≥ min (a_k, a′_k)`.** -/
theorem newGrade_ge (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (n : FC.NewIdx P Y.st π lng) :
    min (P.a Y.st.k) (P.ashell Y.st.k) ≤ (FC.newEntry P Y.st π lng n).grade := by
  rcases n with i | w | w
  · exact (min_le_left _ _).trans (a_le_of_sel P Y.st i.2)
  · show _ ≤ FC.wGrade P Y.st π lng w.1
    exact (le_sum_tGrade P Y.st π lng w.1.2.2.1 _).trans (Nat.le_add_left _ _)
  · show _ ≤ FC.qGrade P Y.st π lng w
    exact (le_sum_tGrade P Y.st π lng w.2.2.1 _).trans (Nat.le_add_left _ _)

end Grades

/-! ## 3. The pass, the filter, the step -/

/-- **The pass keeps the floor** when `m ≤ min (a_k, a′_k)`. -/
theorem sFloor_cpassC (P : PX.Params) (Y : GState L) (π : I1WPass.Prim Y.st)
    (lng : Y.st.ord.idx → Prop) {K : Finset (Fin L)} {m : ℕ} (h : SFloor K m Y.st)
    (hm : m ≤ min (P.a Y.st.k) (P.ashell Y.st.k)) : SFloor K m (FC.cpassC P Y π lng).st := by
  rintro ((q | n) | z)
  · exact h q
  · exact Or.inr (hm.trans (newGrade_ge P Y π lng n))
  · refine Or.inr (hm.trans ?_)
    show _ ≤ FC.zGrade P Y.st π lng z
    exact (min_le_left _ _).trans ((a_le_of_sel P Y.st z.2.1.1.2.1).trans (Nat.le_add_right _ _))

/-- The pass of the run (`FC.wPassC`) keeps the floor. -/
theorem sFloor_wPassC (par : I1FRun.Params) (W : WPar) (x : WSt L) {K : Finset (Fin L)} {m : ℕ}
    (h : SFloor K m x.Y.st) (hm : m ≤ min (W.P.a x.Y.st.k) (W.P.ashell x.Y.st.k)) :
    SFloor K m (FC.wPassC par W x).st :=
  sFloor_cpassC W.P x.Y _ _ h hm

/-- **A zeroing filter keeps the floor.** -/
theorem sFloor_setPend {K : Finset (Fin L)} {m : ℕ} (Z : GState L) (A : Z.st.pend.idx → Op L)
    (hA : ∀ q, A q = (Z.st.pend.entry q).op ∨ A q = 0) (h : SFloor K m Z.st) :
    SFloor K m (QPFRowRing.setPend Z A).st := by
  intro q
  rcases hA q with he | he
  · rcases h q with h1 | h1
    · left; show MFI.SupportedOn Kᶜ (A q); rw [he]; exact h1
    · exact Or.inr h1
  · left; show MFI.SupportedOn Kᶜ (A q); rw [he]; exact supp_zero _

/-- **A zeroing filter**: it replaces each pending operator by itself or by `0`. -/
def Zeroing (fl : GState L → GState L) : Prop :=
  ∀ Z : GState L, ∃ A : Z.st.pend.idx → Op L, fl Z = QPFRowRing.setPend Z A ∧
    ∀ q, A q = (Z.st.pend.entry q).op ∨ A q = 0

/-- **The filter of option (e) is a zeroing filter.** -/
theorem zeroing_zeroBad (P : PX.Params) (bs : List Trip) : Zeroing (L := L) (QPFRowRing.zeroBad P bs) :=
  fun Z => ⟨_, rfl, fun q => by
    by_cases hq : QPFRowPend.Bad P Z bs q
    · right; simp only [hq, ↓reduceIte]
    · left; simp only [hq, ↓reduceIte]⟩

/-- Witness: the identity filter is a zeroing filter. -/
theorem zeroing_id : Zeroing (L := L) id :=
  fun Z => ⟨fun q => (Z.st.pend.entry q).op, (QPFRowRing.setPend_self Z).symm, fun _ => Or.inl rfl⟩

theorem sFloor_zeroing {fl : GState L → GState L} (hfl : Zeroing fl) {K : Finset (Fin L)} {m : ℕ}
    (Z : GState L) (h : SFloor K m Z.st) : SFloor K m (fl Z).st := by
  obtain ⟨A, he, hA⟩ := hfl Z
  rw [he]
  exact sFloor_setPend Z A hA h

/-- **`T` keeps operators supported off `K`** under conjugation. -/
def CarryOff (K : Finset (Fin L)) (T : Op L) : Prop :=
  ∀ A : Op L, MFI.SupportedOn Kᶜ A → MFI.SupportedOn Kᶜ (T * A * star T)

/-- **`CarryOff` from a rotation supported off `K`** (O8 at births whose blocks miss `K`). -/
theorem carryOff_of_supp {K : Finset (Fin L)} {T : Op L} (hT : MFI.SupportedOn Kᶜ T) : CarryOff K T :=
  fun _ hA => supp_mul (supp_mul hT hA) (supp_star hT)

/-- **`CarryOff` at the core's own step**: the total rotation is `U V` with `U` unitary and supported on `K`
(the core's rotation on its block) and `V` supported off `K` (the other births of the clock, blocks off `K`). -/
theorem carryOff_of_split {K : Finset (Fin L)} {U V : Op L} (hU : MFI.SupportedOn K U)
    (hUU : U * star U = 1) (hV : MFI.SupportedOn Kᶜ V) : CarryOff K (U * V) := by
  intro A hA
  have hB : MFI.SupportedOn Kᶜ (V * A * star V) := supp_mul (supp_mul hV hA) (supp_star hV)
  have hc : Commute U (V * A * star V) := QPCI.Sc.commute_disj hU hB disjoint_compl_right
  have e : U * V * A * star (U * V) = V * A * star V := by
    rw [star_mul, show U * V * A * (star V * star U) = (U * (V * A * star V)) * star U by
      simp only [Matrix.mul_assoc], hc.eq, Matrix.mul_assoc, hUU, Matrix.mul_one]
  rw [e]
  exact hB

/-- Witness: the trivial rotation. -/
theorem carryOff_one (K : Finset (Fin L)) : CarryOff K (1 : Op L) :=
  carryOff_of_supp (supp_one _)

/-- **A step keeps the floor** when its total rotation keeps operators supported off `K`. -/
theorem sFloor_out {Z : GState L} (g : GData Z) (cn : g.tIdx → Bool) {K : Finset (Fin L)} {m : ℕ}
    (h : SFloor K m Z.st) (hc : CarryOff K (g.Tall : Op L)) : SFloor K m (outR g cn).st := by
  intro q
  rcases h q.1 with h1 | h1
  · exact Or.inl (hc _ h1)
  · exact Or.inr h1

/-- **The core's own step.** On a state whose bad records (for the list `bsF`) are zero, with the pending
operators supported on extent ∪ zoneᶜ (O7, zone form), the block `K ⊆` zone and `K ⊆` the guard of the birth
`τP` of the step, that birth in `bsF`, `m ≤ b_k`, and the step's rotation keeping `K`-off operators off `K`:
every surviving pending record satisfies the floor. -/
theorem sFloor_out_birth (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)
    (t : Fin bs.length → unitaryGroup (Config L) ℂ) (cn : TIx L bs → Bool) (bsF : List Trip)
    (τP : TIx L bs) {K Zn : Finset (Fin L)} {m : ℕ}
    (hiso : ∀ q, QPFRowPend.Bad P Z bsF q → (Z.st.pend.entry q).op = 0)
    (hsupp : ∀ q, MFI.SupportedOn (QPD8.ext Z q ∪ Znᶜ) (Z.st.pend.entry q).op)
    (hKZ : K ⊆ Zn) (hKS : K ⊆ clip L (bs.get τP.1).2.2) (hmem : bs.get τP.1 ∈ bsF)
    (hm : m ≤ P.b Z.st.k) (hc : CarryOff K ((stepDataT P Z R' bs t).Tall : Op L)) :
    SFloor K m (outR (stepDataT P Z R' bs t) cn).st := by
  intro q
  obtain ⟨q, hq, -⟩ := q
  have hfl : MFI.SupportedOn Kᶜ (Z.st.pend.entry q).op ∨ m ≤ (Z.st.pend.entry q).grade := by
    by_cases hd : Disjoint (QPD8.ext Z q) K
    · left
      refine supp_mono (hsupp q) fun x hx => ?_
      rcases Finset.mem_union.1 hx with h1 | h1
      · exact Finset.mem_compl.2 fun hxK => Finset.disjoint_left.1 hd h1 hxK
      · exact Finset.mem_compl.2 fun hxK => (Finset.mem_compl.1 h1) (hKZ hxK)
    · by_cases hg : P.b Z.st.k ≤ (Z.st.pend.entry q).grade
      · exact Or.inr (hm.trans hg)
      · by_cases hb : QPFRowPend.Bad P Z bsF q
        · left; rw [hiso q hb]; exact supp_zero _
        · exfalso
          obtain ⟨y, hyE, hyK⟩ := Finset.not_disjoint_iff.1 hd
          have hasg : AsgPend P Z (tC τP) q := by
            by_contra hna
            apply hb
            refine ⟨not_le.1 hg, bs.get τP.1, hmem, ⟨y, Finset.mem_inter.2 ⟨hyE, hKS hyK⟩⟩, ?_⟩
            rintro ⟨hl, hI⟩
            exact hna ⟨not_le.1 hg, hl, hI⟩
          have hq' : (if h : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q then some (Classical.choose h)
              else none) = none := hq
          simp only [show ∃ τ : TIx L bs, AsgPend P Z (tC τ) q from ⟨τP, hasg⟩, ↓reduceDIte] at hq'
          exact absurd hq' (Option.some_ne_none _)
  rcases hfl with h1 | h1
  · exact Or.inl (hc _ h1)
  · exact Or.inr h1

/-! ## 4. Along the filtered run -/

section Run
variable (par : I1FRun.Params) (W : WPar) (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ)
  (fl : ℕ → GState L → GState L) (Y0 : GState L) (F0 : PP.Reg) (H : I1Hist.Hist)

/-- The filtered pre-birth state of clock `j` (the state the births of clock `j` act on). -/
abbrev zF (j : ℕ) : GState L :=
  fl j (FC.wPassC par W (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H j))

/-- The step datum of clock `j` of the filtered run. -/
abbrev gF (j : ℕ) : GData (zF par W R cn ω o fl Y0 F0 H j) :=
  stepDataT W.P (zF par W R cn ω o fl Y0 F0 H j)
    (cc (commitBs (cfg W.par (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H j).Y.st.k)
      (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H j).F (birthsAt H j))) (birthsAt H j)
    (fun i => R j ((birthsAt H j).get i) (zF par W R cn ω o fl Y0 F0 H j))

theorem wRunF_succ_Y (j : ℕ) :
    (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H (j + 1)).Y =
      outR (gF par W R cn ω o fl Y0 F0 H j) (fun τ => cn j ((birthsAt H j).get τ.1)) := rfl

/-- **The floor right after the core's step, on the filtered run**: the filter at the core's clock `kP` is
`zeroBad` for a list `bsF` containing the core's birth `τP`; the pending supports in zone form (D2's
`QUSv.ZInv`, O7) at the filtered pre-birth state; the block `K` inside the zone and the guard; `m ≤ b_k`; and
`CarryOff` for the step's rotation. -/
theorem sFloor_birth_wRunF {K Zn : Finset (Fin L)} {m kP : ℕ} (bsF : List Trip)
    (hflP : fl kP = QPFRowRing.zeroBad W.P bsF) (τP : TIx L (birthsAt H kP))
    (hz : QUSv.ZInv Zn (zF par W R cn ω o fl Y0 F0 H kP).st) (hKZ : K ⊆ Zn)
    (hKS : K ⊆ clip L ((birthsAt H kP).get τP.1).2.2) (hmem : (birthsAt H kP).get τP.1 ∈ bsF)
    (hm : m ≤ W.P.b (zF par W R cn ω o fl Y0 F0 H kP).st.k)
    (hc : CarryOff K ((gF par W R cn ω o fl Y0 F0 H kP).Tall : Op L)) :
    SFloor K m (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H (kP + 1)).Y.st := by
  rw [wRunF_succ_Y]
  refine sFloor_out_birth W.P _ _ _ _ _ bsF τP ?_ (fun q => hz.pend q) hKZ hKS hmem hm hc
  intro q hq
  have e : zF par W R cn ω o fl Y0 F0 H kP =
      QPFRowRing.zeroBad W.P bsF (FC.wPassC par W (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H kP)) := by
    show fl kP _ = _
    rw [hflP]
  revert q
  rw [e]
  exact fun q hq => QPD8.zeroBad_op_of_bad W.P bsF
    (FC.wPassC par W (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H kP)) q hq

/-- **The floor along the filtered run**: from the state after the core's step (clock `kP`) to every later
clock `j ≤ N`, under: the floor after the core's step (`hP`, e.g. `sFloor_out_birth`), zeroing filters, the
schedule `m ≤ min (a_k, a′_k)` at the later passes, and `CarryOff` at the later steps. -/
theorem sFloor_wRunF {K : Finset (Fin L)} {m kP N : ℕ}
    (hP : SFloor K m (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H (kP + 1)).Y.st)
    (hfl : ∀ j, Zeroing (fl j))
    (hm : ∀ j, kP < j → j < N →
      m ≤ min (W.P.a (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H j).Y.st.k)
        (W.P.ashell (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H j).Y.st.k))
    (hc : ∀ j, kP < j → j < N → CarryOff K ((gF par W R cn ω o fl Y0 F0 H j).Tall : Op L)) :
    ∀ j, kP < j → j ≤ N → SFloor K m (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H j).Y.st := by
  intro j hj hjN
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hjP : j = kP
    · subst hjP; exact hP
    · have hlt : kP < j := by omega
      have h0 := ih hlt (by omega)
      have h1 := sFloor_wPassC par W _ h0 (hm j hlt (by omega))
      have h2 := sFloor_zeroing (hfl j) _ h1
      rw [wRunF_succ_Y]
      exact sFloor_out _ _ h2 (hc j hlt (by omega))

/-- **`LaterTableItems` on the filtered run, `moved := False`**: at the filtered pre-birth state of every
clock `jQ` after the core's clock `kP`, for every table `τ` of that step and two labels agreeing off `K`. -/
theorem laterTableItems_wRunF {K : Finset (Fin L)} {m kP jQ : ℕ} {u v : Config L}
    (huv : ∀ x, x ∉ K → u x = v x)
    (hP : SFloor K m (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H (kP + 1)).Y.st)
    (hfl : ∀ j, Zeroing (fl j))
    (hm : ∀ j, kP < j → j ≤ jQ →
      m ≤ min (W.P.a (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H j).Y.st.k)
        (W.P.ashell (QPFRowRing.wRunF par W R cn ω o fl Y0 F0 H j).Y.st.k))
    (hc : ∀ j, kP < j → j < jQ → CarryOff K ((gF par W R cn ω o fl Y0 F0 H j).Tall : Op L))
    (hQ : kP < jQ) (R' : PP.Reg) (bs : List Trip) (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (τ : TIx L bs) :
    QCRouteC.LaterTableItems W.P (zF par W R cn ω o fl Y0 F0 H jQ) R' bs t τ u v m (fun _ => False) := by
  have h0 := sFloor_wRunF par W R cn ω o fl Y0 F0 H hP hfl (fun j h1 h2 => hm j h1 h2.le) hc jQ hQ le_rfl
  have h1 := sFloor_wPassC par W _ h0 (hm jQ hQ le_rfl)
  exact laterTableItems_of_sFloor W.P _ R' bs t τ huv (sFloor_zeroing (hfl jQ) _ h1)

end Run

/-! ## 5. The schedule inputs -/

/-- **`b_k ≥ a_k`** (`b_k = a_{k+1}`) for a monotone schedule. -/
theorem a_le_b (P : PX.Params) (hP : Monotone P.a) (k : ℕ) : P.a k ≤ P.b k :=
  hP (Nat.le_succ k)

/-- **At `F3`'s schedule** (`PT ε`): for `k₀ < k`, `a_{k₀} ≤ min (a_k, a′_k)`; so the floor `m = a_{k₀}`
survives every later pass. (`a′_k = ⌊(39/40) a_k⌋ ≥ (19/20) a_k ≥ (19/20)(17/10) a_{k-1} ≥ a_{k-1}`.) -/
theorem floor_PT (ε : ℝ) {k₀ k : ℕ} (hk : k₀ < k) :
    (QPConstEx.PT ε).a k₀ ≤ min ((QPConstEx.PT ε).a k) ((QPConstEx.PT ε).ashell k) := by
  rw [QPConstEx.PT_a, QPConstEx.PT_ashell]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hmono : QPConstEx.aT k₀ ≤ QPConstEx.aT j := QPConstEx.aT_strictMono.monotone (by omega)
  refine le_min (hmono.trans (QPConstEx.aT_strictMono.monotone (Nat.le_succ j))) ?_
  have h1 := QPConstEx.ashT_ge (j + 1)
  have h2 := (QPConstEx.aT_ratio j).1
  have h3 : (QPConstEx.aT j : ℝ) ≤ QPConstEx.ashT (j + 1) := by
    have : (0 : ℝ) ≤ QPConstEx.aT j := Nat.cast_nonneg _
    nlinarith
  exact hmono.trans (by exact_mod_cast h3)

/-- **The floor `m = a_{k+1}` (= `b_k`) is NOT covered at `F3`**: the paid grade floor of a crowded shell at the
next pass is `a′_{k+1} < a_{k+1}`, so `m ≤ min (a_{k+1}, a′_{k+1})` fails. Only floors `m ≤ a′_{k+1}` (e.g.
`m = a_k`, `floor_PT`) survive the passes by this route. -/
theorem ashell_lt_a_PT (ε : ℝ) (j : ℕ) : (QPConstEx.PT ε).ashell (j + 1) < (QPConstEx.PT ε).a (j + 1) := by
  rw [QPConstEx.PT_a, QPConstEx.PT_ashell]
  unfold QPConstEx.ashT
  simp only [Nat.add_one_ne_zero, ↓reduceIte]
  have h40 := QPConstEx.aT_ge j
  have hpos : (0 : ℝ) < QPConstEx.aT (j + 1) := by exact_mod_cast (show 0 < QPConstEx.aT (j + 1) by omega)
  have hlt : (39 / 40 : ℝ) * QPConstEx.aT (j + 1) < QPConstEx.aT (j + 1) := by linarith
  exact (Nat.floor_lt (by positivity)).2 hlt

/-! ## 6. Witness of the floor with a low record (non-vacuity of the "supported off `K`" branch) -/

/-- **A low pending record supported off `K` satisfies the floor**: the toy state of `QPFRowPend` (one pending
record of grade `0`, operator `0`), any `K`, the floor `m = 1 > 0`. -/
theorem toy_sFloor (K : Finset (Fin 1)) : SFloor K 1 QPFRowPend.toyZ.st ∧
    ¬ (1 ≤ (QPFRowPend.toyZ.st.pend.entry ()).grade) :=
  ⟨fun _ => Or.inl (supp_zero _), by decide⟩

end QPD8b
