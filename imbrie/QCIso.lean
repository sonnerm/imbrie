import imbrie.QPRun
import imbrie.QPRaise
import imbrie.I1OpStep
import imbrie.I1OpRun
import imbrie.I1WRun
import imbrie.QUO2aRun
import imbrie.QCRem
import imbrie.QPT1Price
import imbrie.QPRLT1
import imbrie.QXFinal
import imbrie.QPCIIsoOwn
import imbrie.QPCIIsoFinal
import imbrie.QCInv

/-! # QCIso · the pending ledger at a birth: isolation, liveness, and the reduction of `QCInv.PendIso`

`QCInv.PendIso`: the rotation of a strong step fixes every pending record of grade `< b_K` that stays
(`LowStay`: not covered by a committed `C`). It is not a consequence of the definitions of the step. Here:

**1. Upstream's isolation `QPCI.Reg.IsoHyp` is typed at RAISES, not at births.** `TestCtx` asks
`.raise C ∈ logAt (j+1)` and a round `R1.round = .next (R1.raise C b) (.raise C)`: the candidate whose gate
FAILED. A birth is an event of the last round (`.done`), where every gate passed; a `C` born at a stage was not
raised at that stage (`PP.A6_raise_ineligible`). So `IsoHyp` says nothing about the births of the step.
But its proof uses the raise only to get a reachable register with forward coverage at which
`cand C = .ok B`; the last round has that too. **`isoBirth_run`** is `isoHyp_run` at a birth `(C, B, S)` of
the log, with the same hypotheses (`LegalRunHyp`, `G + C_org ≤ A`): a pending record of `passZ` of grade
`< a_{j+2}` whose origin is nonzero at creation and whose extent meets `clip L S` has `I_o ⊆ clip L C`.
`birth_of_run_fwd`, `birth_of_log_fwd`: the register of the last round. `isoAt_canon`, `isoAt_FX`: the
statement `IsoAt` at the canonical run and at `FX ρ0 εx`.

**2. The reduction (the coordinator's lemma A3).** `PendOff P Z bs X`: the extent `phys (base q)` of every
`LowStay` record is disjoint from `X τ` for every birth `τ`; `PendOffNz`: the same for the records with
`op ≠ 0`. `pendIsoT_of_off`: if every rotation `t τ` is supported on `X τ` and every pending record on its
extent ((J2).pend), `PendOffNz` gives that `Tall` fixes every `LowStay` record: for ANY rotations (the step
`QUO2aRun.stepDataT`), in particular the rule's (`pendIso_of_off`: `QCInv.PendIso`).
`off_of_iso`: `IsoAt` gives `PendOffNz` at `X τ = clip L S_τ` (the guard). `pendIso_canon`: `PendIso` at the
canonical run from `LegalRunHyp`, `G + C_org ≤ A` and guard locality of the rotations.
NOTE: a rotation `I1OpStep.sRot` is a CONTROLLED unitary on `clip L B`; it is supported on a set carrying the
birth matrix (`I1VFrame.sRot_supp`), not on `clip L B`.

**3. No pending record has a dead origin** (question (d)(i), Q6). `LiveAll Z`. `liveAll_cpassC`: the pass gives
every new record a live origin and keeps the others. `sRet_false_of_stay`, `liveAll_outR`: a staying record is
not covered, so its origin is not retired. `liveAll_wRunR`, `liveAll_runR`, `liveAll_zR`: along the provider run
of a row (any provider, any table modes, any history), at every clock, after the pass too. `liveAll_fstartY`:
the canonical formal start.

**4. The provider run** (question (iv)). `PendAgree P Z Z' bs`: ONE hypothesis: every nonzero pending record of
`Z'` of grade `< b` whose extent meets the guard of a birth of `bs` is a pending record of `Z` with the same
operator, grade, extent and origin interval. `isoAt_of_agree`: then `IsoAt` passes from `Z` to `Z'`.
`pendIso_provider`: at a row, at the input `x`, clock `k`: isolation at births of the canonical run at
`ofBox e x` (`isoAt_canon`), `PendAgree` with `passZ F γ (ofBox e x) L j`, the births of the local history
being births of the canonical log, (J2).pend and guard locality of the provider give that `Tall` of the
provider step fixes every `LowStay` record.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators NNReal
open Matrix MBL
open ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPRaise
open Birth.Stage (Numerics)

namespace QCIso
open I1OpStep I1OpRun I1WRun QCInv QUO2aRun QCRem QPT1Price QPRLT1

variable {L : ℕ}

/-! ## 1. A product of gates fixes what its factors fix -/

/-- A unitary that commutes with `A` fixes it under conjugation. -/
theorem conj_fix (T : unitaryGroup (Config L) ℂ) {A : Op L} (h : Commute (T : Op L) A) :
    (T : Op L) * A * star (T : Op L) = A := by
  have h1 : (T : Op L) * star (T : Op L) = 1 := T.2.2
  rw [h.eq, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- `Tall` commutes with every operator that each of its factors commutes with. -/
theorem commute_Tall_of_factors {I : PX.Inter L} (s : PX.StrongData I) {A : Op L}
    (h : ∀ c', Commute (s.T c' : Op L) A) : Commute (s.Tall : Op L) A := by
  unfold StrongData.Tall BHComponents.gates
  rw [I1VFrame.coe_list_prod]
  refine Commute.list_prod_left _ _ fun u hu => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
  obtain ⟨c', rfl⟩ := List.mem_ofFn.1 hy
  exact h c'

/-! ## 2. The reduction: `PendOff` and locality of the rotations give `PendIso` -/

section Off
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

/-- With every rotation `t τ` supported on `X τ`, `Tall` of the step commutes with every operator supported
on a set disjoint from all `X τ`. -/
theorem commute_TallT (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (X : TIx L bs → Finset (Fin L)) {K : Finset (Fin L)} {A : Op L}
    (hrot : ∀ τ : TIx L bs, MFI.SupportedOn (X τ) (t τ.1 : Op L))
    (hA : MFI.SupportedOn K A) (hdis : ∀ τ : TIx L bs, Disjoint (X τ) K) :
    Commute ((stepDataT P Z R' bs t).Tall : Op L) A := by
  apply commute_Tall_of_factors
  intro c'
  show Commute ((stepStrongT P Z R' bs t).T c' : Op L) A
  by_cases hex : ∃ τ : TIx L bs, sCell R' bs τ = c'
  · have hT : (stepStrongT P Z R' bs t).T c' = t (Classical.choose hex).1 := by
      simp only [stepStrongT, hex, ↓reduceDIte]
    rw [hT]
    exact BoundedMBL.commute_supported_disjoint (hrot _) hA (hdis _)
  · have hT : (stepStrongT P Z R' bs t).T c' = 1 := by
      simp only [stepStrongT, hex, ↓reduceDIte]
    rw [hT]
    exact Commute.one_left _

/-- **`PendOff`** (value-free form): the extent of every `LowStay` record misses every `X τ`. -/
def PendOff (X : TIx L bs → Finset (Fin L)) : Prop :=
  ∀ q, LowStay P Z bs q → ∀ τ : TIx L bs,
    Disjoint (X τ) (Z.st.part.phys (Z.st.pend.entry q).base)

/-- **`PendOffNz`**: the same for the `LowStay` records that are not zero. -/
def PendOffNz (X : TIx L bs → Finset (Fin L)) : Prop :=
  ∀ q, LowStay P Z bs q → (Z.st.pend.entry q).op ≠ 0 → ∀ τ : TIx L bs,
    Disjoint (X τ) (Z.st.part.phys (Z.st.pend.entry q).base)

theorem PendOff.nz {X : TIx L bs → Finset (Fin L)} (h : PendOff P Z bs X) : PendOffNz P Z bs X :=
  fun q hq _ τ => h q hq τ

/-- **A3, any rotations.** If every pending record is supported on its extent ((J2).pend), every rotation
`t τ` on `X τ`, and the extent of every nonzero `LowStay` record misses every `X τ`, then `Tall` of the step
`stepDataT P Z R' bs t` fixes every `LowStay` record. -/
theorem pendIsoT_of_off (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (X : TIx L bs → Finset (Fin L))
    (hsup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op)
    (hrot : ∀ τ : TIx L bs, MFI.SupportedOn (X τ) (t τ.1 : Op L))
    (hoff : PendOffNz P Z bs X) (q : Z.st.pend.idx) (hq : LowStay P Z bs q) :
    ((stepDataT P Z R' bs t).Tall : Op L) * (Z.st.pend.entry q).op *
        star ((stepDataT P Z R' bs t).Tall : Op L) = (Z.st.pend.entry q).op := by
  by_cases h0 : (Z.st.pend.entry q).op = 0
  · rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  · exact conj_fix _ (commute_TallT P Z R' bs t X hrot (hsup q) (fun τ => hoff q hq h0 τ))

/-- **A3 at the rule's rotations: `QCInv.PendIso`.** -/
theorem pendIso_of_off (D : Diag L) (X : TIx L bs → Finset (Fin L))
    (hsup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op)
    (hrot : ∀ τ : TIx L bs, MFI.SupportedOn (X τ) (sRot P D Z (tC τ) (tB τ) : Op L))
    (hoff : PendOffNz P Z bs X) : PendIso P D Z R' bs := by
  intro q hq
  have h := pendIsoT_of_off P Z R' bs (fun i => sRot P D Z (bs.get i).1 (bs.get i).2.1) X hsup
    (fun τ => hrot τ) hoff q hq
  rw [stepDataT_own] at h
  exact h

/-! ### Isolation at the births of a step -/

/-- **`IsoAt`: isolation at the births `bs` on the state `Z`.** A nonzero pending record of grade `< b_K`
whose extent meets the guard `S` of a birth `(C, B, S)` of `bs` has a live origin with `I_o ⊆ clip L C`. -/
def IsoAt : Prop :=
  ∀ b ∈ bs, ∀ q : Z.st.pend.idx, (Z.st.pend.entry q).grade < P.b Z.st.k →
    (Z.st.pend.entry q).op ≠ 0 →
    (Z.st.part.phys (Z.st.pend.entry q).base ∩ clip L b.2.2).Nonempty →
    Z.geo.live (Z.orig q) = true ∧ (Z.ori q).I ⊆ clip L b.1

variable {P Z bs}

theorem IsoAt.mono {bs' : List Trip} (h : IsoAt P Z bs) (hsub : ∀ b ∈ bs', b ∈ bs) :
    IsoAt P Z bs' := fun b hb => h b (hsub b hb)

/-- **Isolation gives `PendOffNz` at the guards.** -/
theorem off_of_iso (h : IsoAt P Z bs) :
    PendOffNz P Z bs (fun τ => clip L (bs.get τ.1).2.2) := by
  intro q hq h0 τ
  by_contra hnd
  have hne : (Z.st.part.phys (Z.st.pend.entry q).base ∩ clip L (bs.get τ.1).2.2).Nonempty := by
    rw [Finset.inter_comm]
    exact Finset.not_disjoint_iff_nonempty_inter.1 hnd
  obtain ⟨hl, hI⟩ := h (bs.get τ.1) (List.get_mem bs τ.1) q hq.1 h0 hne
  exact hq.2 ⟨hl, τ, hI⟩

variable (P Z bs)

/-- **`PendIso` from isolation**, any rotations supported on the guards. -/
theorem pendIsoT_of_iso (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (hsup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op)
    (hrot : ∀ τ : TIx L bs, MFI.SupportedOn (clip L (bs.get τ.1).2.2) (t τ.1 : Op L))
    (hiso : IsoAt P Z bs) (q : Z.st.pend.idx) (hq : LowStay P Z bs q) :
    ((stepDataT P Z R' bs t).Tall : Op L) * (Z.st.pend.entry q).op *
        star ((stepDataT P Z R' bs t).Tall : Op L) = (Z.st.pend.entry q).op :=
  pendIsoT_of_off P Z R' bs t _ hsup hrot (off_of_iso hiso) q hq

/-- **`QCInv.PendIso` from isolation**, at the rule's rotations supported on the guards. -/
theorem pendIso_of_iso (D : Diag L)
    (hsup : ∀ q, MFI.SupportedOn (Z.st.part.phys (Z.st.pend.entry q).base) (Z.st.pend.entry q).op)
    (hrot : ∀ τ : TIx L bs,
      MFI.SupportedOn (clip L (bs.get τ.1).2.2) (sRot P D Z (tC τ) (tB τ) : Op L))
    (hiso : IsoAt P Z bs) : PendIso P D Z R' bs :=
  pendIso_of_off P Z R' bs D _ hsup hrot (off_of_iso hiso)

end Off

/-! ## 3. No pending record has a dead origin -/

/-- Every pending record has a live origin. -/
def LiveAll (Z : GState L) : Prop := ∀ q, Z.geo.live (Z.orig q) = true

section Live
variable (P : PX.Params) (Z : GState L) (R' : PP.Reg) (bs : List Trip)

/-- **The origin of a staying record is not retired.** -/
theorem sRet_false_of_stay (t : Fin bs.length → unitaryGroup (Config L) ℂ) (q : Z.st.pend.idx)
    (ha : (stepDataT P Z R' bs t).asgQ q = none) (hr : (stepDataT P Z R' bs t).rel q = false) :
    sRet Z bs (Z.orig q) = false := by
  cases hs : sRet Z bs (Z.orig q)
  · rfl
  · exfalso
    have hc : Z.geo.live (Z.orig q) = true ∧
        ∃ τ : TIx L bs, (Z.geo.origin (Z.orig q)).I ⊆ clip L (tC τ) := of_decide_eq_true hs
    by_cases hg : (Z.st.pend.entry q).grade < P.b Z.st.k
    · have hex : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q := by
        obtain ⟨hl, τ, hτ⟩ := hc
        exact ⟨τ, hg, hl, hτ⟩
      have ha' : (if h : ∃ τ : TIx L bs, AsgPend P Z (tC τ) q then some (Classical.choose h)
          else none) = none := ha
      simp only [hex, ↓reduceDIte] at ha'
      exact absurd ha' (Option.some_ne_none _)
    · have hr' : (decide (P.b Z.st.k ≤ (Z.st.pend.entry q).grade) && sRet Z bs (Z.orig q)) =
          false := hr
      rw [hs, Bool.and_true, decide_eq_false_iff_not] at hr'
      exact hr' (not_lt.1 hg)

/-- **A strong step keeps `LiveAll`** (any rotations, any table modes). -/
theorem liveAll_outR (t : Fin bs.length → unitaryGroup (Config L) ℂ)
    (cn : (stepDataT P Z R' bs t).tIdx → Bool) (h : LiveAll Z) :
    LiveAll (outR (stepDataT P Z R' bs t) cn) := by
  rintro ⟨q, ha, hr⟩
  show (Z.geo.live (Z.orig q) && !sRet Z bs (Z.orig q)) = true
  rw [h q, sRet_false_of_stay P Z R' bs t q ha hr]
  rfl

/-- **The pass keeps `LiveAll`**: new records get new, live origins; the others keep theirs. -/
theorem liveAll_cpassC (Y : GState L) (π : I1WPass.Prim Y.st) (lng : Y.st.ord.idx → Prop)
    (h : LiveAll Y) : LiveAll (PX.FC.cpassC P Y π lng) := by
  intro q
  rcases q with (q | i | w | w) | z
  · exact h q
  · rfl
  · rfl
  · exact h _
  · rfl

end Live

section LiveRun
variable (par : I1FRun.Params) (W : WPar)

theorem liveAll_wPassC (x : WSt L) (h : LiveAll x.Y) : LiveAll (PX.FC.wPassC par W x) := by
  unfold PX.FC.wPassC
  exact liveAll_cpassC W.P x.Y (I1WTRun.compPrimT par W.P x.F x.gt x.Y.st)
    (I1JPass.IsLongF W.P x.Y.st) h

/-- **`LiveAll` along the provider run copy**, from the start. -/
theorem liveAll_wRunR (R : Prov L) (cn : TabMode) (ω : Disorder) (o : ℤ) (Y0 : GState L)
    (F0 : PP.Reg) (H : I1Hist.Hist) (h0 : LiveAll Y0) :
    ∀ j, LiveAll (wRunR par W R cn ω o Y0 F0 H j).Y
  | 0 => fun q => h0 q
  | j + 1 => by
    rw [wRunR_succ]
    exact liveAll_outR W.P _ _ _ _ _
      (liveAll_wPassC par W _ (liveAll_wRunR R cn ω o Y0 F0 H h0 j))

/-- The canonical formal start has only live origins. -/
theorem liveAll_fstartY (P : PX.Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)
    (plus : Config L) : LiveAll (PX.FC.fstartY P n μ ω o L plus) :=
  fun _ => rfl

end LiveRun

section LiveRow
variable (F : RuleFam) (par' : I1FRun.Params) (γ : ℝ) (L : ℕ) (e : CD.Key) (r : RowKey)

/-- **(d)(i), Q6: no pending record of the provider run of a row has a dead origin**, at any clock. -/
theorem liveAll_runR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ) :
    LiveAll (runR F par' γ L e r R cn x k).Y :=
  liveAll_wRunR par' _ R cn _ 0 _ _ _ (liveAll_fstartY _ _ _ _ 0 _) k

/-- The same after the pass of clock `k` (the state the births of clock `k` are read on). -/
theorem liveAll_zR (R : Prov L) (cn : TabMode) (x : coords e → ℝ) (k : ℕ) :
    LiveAll (zR F par' γ L e r R cn x k) :=
  liveAll_wPassC par' _ _ (liveAll_runR F par' γ L e r R cn x k)

end LiveRow

/-! ## 4. Isolation through an agreement of pending records -/

section Agree
variable (P : PX.Params) (Z Z' : GState L) (bs : List Trip)

/-- **The agreement hypothesis** (one statement): every nonzero pending record of `Z'` of grade `< b_K` whose
extent meets the guard of a birth of `bs` is a pending record of `Z` with the same operator, grade, extent
and origin interval. -/
def PendAgree : Prop :=
  ∀ b ∈ bs, ∀ q' : Z'.st.pend.idx, (Z'.st.pend.entry q').grade < P.b Z'.st.k →
    (Z'.st.pend.entry q').op ≠ 0 →
    (Z'.st.part.phys (Z'.st.pend.entry q').base ∩ clip L b.2.2).Nonempty →
    ∃ q : Z.st.pend.idx, (Z.st.pend.entry q).op = (Z'.st.pend.entry q').op ∧
      (Z.st.pend.entry q).grade = (Z'.st.pend.entry q').grade ∧
      Z.st.part.phys (Z.st.pend.entry q).base = Z'.st.part.phys (Z'.st.pend.entry q').base ∧
      (Z.ori q).I = (Z'.ori q').I

variable {P Z Z' bs}

/-- **Isolation passes through the agreement** (the two states at the same clock, `Z'` with live origins). -/
theorem isoAt_of_agree (hk : Z'.st.k = Z.st.k) (hl : LiveAll Z') (hiso : IsoAt P Z bs)
    (ha : PendAgree P Z Z' bs) : IsoAt P Z' bs := by
  intro b hb q' hg h0 hm
  obtain ⟨q, hop, hgr, hbase, hI⟩ := ha b hb q' hg h0 hm
  have hg' : (Z.st.pend.entry q).grade < P.b Z.st.k := by rw [hgr, ← hk]; exact hg
  have h0' : (Z.st.pend.entry q).op ≠ 0 := by rw [hop]; exact h0
  have hm' : (Z.st.part.phys (Z.st.pend.entry q).base ∩ clip L b.2.2).Nonempty := by
    rw [hbase]; exact hm
  obtain ⟨-, hsub⟩ := hiso b hb q hg' h0' hm'
  exact ⟨hl q', by rw [← hI]; exact hsub⟩

end Agree

/-! ## 5. Isolation at the births of the canonical run -/

section Canon
open QPCI QPCI.Iso

/-- **A birth of the log comes from the last round at a reachable register with forward coverage**, where
its candidate passed: `birth C B S` in the log of `runFuel` (not already in `log`) gives `R1` with
`BF R0 R1`, `R1.cand c C = .ok B`, `S = o.guard B`. -/
theorem birth_of_run_fwd (c : PP.StepCfg) (o : PP.Oracle) (R0 : PP.Reg) (C B S : PP.Iv) (f : ℕ) :
    ∀ (R : PP.Reg) (log : List PP.Event) (R' : PP.Reg) (log' : List PP.Event), BF R0 R →
      PP.runFuel c o f R log = .done R' log' → PP.Event.birth C B S ∈ log' →
      PP.Event.birth C B S ∈ log ∨
        ∃ R1, BF R0 R1 ∧ R1.cand c C = .ok B ∧ S = o.guard B := by
  induction f with
  | zero => intro R log R' log' _ h; simp [PP.runFuel] at h
  | succ f ih =>
    intro R log R' log' hI h hC
    rcases hc : R.coalesce c R.opCount with _ | ⟨R1, evs⟩
    · simp [PP.runFuel, hc] at h
    · have hI1 : BF R0 R1 :=
        rsB_coalesce_ind c (BF R0)
          (fun R x y hI hf => ⟨rsB_Inv_findPair c hI.1 hf, fwd_merge hI.2 _⟩) _ R R1 evs hI hc
      have hev := (PP.A1Fuel.coalesce_events c _ R R1 evs hc).2
      have hnot : PP.Event.birth C B S ∉ evs := by
        intro hm
        obtain ⟨x, y, hxy⟩ := hev _ hm
        cases hxy
      cases hr : R1.round c o with
      | next R3 ev =>
        simp only [PP.runFuel, hc, hr] at h
        rcases ih R3 _ R' log' ⟨rsB_Inv_next c o hr hI1.1, fwd_next c o hr hI1.2⟩ h hC with
          hm | hm
        · simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with (hm | hm) | hm
          · exact Or.inl hm
          · exact absurd hm hnot
          · exact absurd hm.symm (PP.A4e.next_not_birth c o R1 R3 ev hr C B S)
        · exact Or.inr hm
      | done R2 evs2 =>
        simp only [PP.runFuel, hc, hr, PP.Result.done.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.mem_append] at hC
        rcases hC with (hm | hm) | hm
        · exact Or.inl hm
        · exact absurd hm hnot
        · right
          rcases PP.A6.round_done_cases c o R1 R2 evs2 hr with ⟨-, -, rfl⟩ |
            ⟨cs, hs, -, -, -, rfl⟩
          · simp at hm
          · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
            obtain ⟨hcs, hok⟩ := PP.A6.scanC_allOk c R1 (R1.eligible c) [] cs hs
            rw [hcs] at hq
            simp only [List.reverse_nil, List.nil_append, List.mem_map] at hq
            obtain ⟨U, hU, rfl⟩ := hq
            obtain ⟨B', hB'⟩ := hok U hU
            have hcand : PP.candIv c R1 U.iv = B' := by
              unfold PP.candIv
              rw [hB']
            simp only [PP.Event.birth.injEq] at hqe
            obtain ⟨h1, h2, h3⟩ := hqe
            refine ⟨R1, hI1, ?_, ?_⟩
            · rw [← h1, ← h2, hcand]
              exact hB'
            · rw [← h3, ← h2]
      | stuck => simp [PP.runFuel, hc, hr] at h

/-- **A birth of the log of a register step comes from a reachable register with forward coverage at
which its candidate passed.** -/
theorem birth_of_log_fwd (c : PP.StepCfg) (o : PP.Oracle) (R : PP.Reg) (C B S : PP.Iv)
    (h : PP.Event.birth C B S ∈ (PP.strongRegLog c o R).2) :
    ∃ R1, BF (R.g1 c o.seeds) R1 ∧ R1.cand c C = .ok B ∧ S = o.guard B := by
  unfold PP.strongRegLog at h
  split at h
  · rename_i R' log hd
    rcases birth_of_run_fwd c o _ C B S _ _ [] R' log ⟨rsB_Inv_refl _, fwd_refl _⟩ hd h with
      hm | hm
    · simp at hm
    · exact hm
  · simp at h

variable {F : RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts}

/-- **Isolation at a birth of the canonical run** (`QPCI.Iso.isoHyp_run` with the raise replaced by a
birth of the log). From `LegalRunHyp` and `G + C_org ≤ A`: at a birth `(C, B, S)` of stage `j + 1`, a pending
record of `passZ F γ ω L j` of grade `< a_{j+2}` whose origin is nonzero at creation and whose extent meets
`clip L S` has `I_o ⊆ clip L C`. -/
theorem isoBirth_run (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    {C B S : PP.Iv} (hlog : PP.Event.birth C B S ∈ F.logAt γ ω L (j + 1))
    (q : (passZ F γ ω L j).st.pend.idx)
    (hgr : ((passZ F γ ω L j).st.pend.entry q).grade < (F.P γ).a (j + 2))
    (hnz : ((passZ F γ ω L j).ori q).nz = true)
    (hmeet : ((passZ F γ ω L j).st.part.phys ((passZ F γ ω L j).st.pend.entry q).base ∩
      clip L S).Nonempty) :
    ((passZ F γ ω L j).ori q).I ⊆ clip L C := by
  by_contra hnot
  have hinv := QPFacts.run_inv h hω L j
  have hWF : PP.WFReg F.par j (F.runAt γ ω L j).2 := hinv.2.2
  have hp := QPCI.passZ_pendInter h hω L j
  -- 1. the origin and its waiting interval after G1
  obtain ⟨hne, e, he, hel, hen, hIe⟩ :=
    ocohZ (F.Pr γ ω) (F.runAt γ ω L j).1 (F.runAt γ ω L j).2 hinv.2.1 hp
      ((passZ F γ ω L j).orig q) (hp.live q) hnz
  have hIe' : ((passZ F γ ω L j).ori q).I = clip L e.iv := hIe
  have hO := originOK_g1 (cfgS F j) (F.runAt γ ω L j).2 (orc F γ ω L j).seeds hWF.o
  obtain ⟨w0, hw0, hsub0⟩ := hO e he hel hen
  -- 2. the register of the last round, with forward coverage
  have h' : PP.Event.birth C B S ∈ (PP.strongRegLog (cfg F.par (F.runAt γ ω L j).1.st.k)
      (orc F γ ω L j) (F.runAt γ ω L j).2).2 := hlog
  rw [QPKeys.clock] at h'
  obtain ⟨R2, ⟨hI2, hF2⟩, hB2, hS⟩ := birth_of_log_fwd _ _ _ C B S h'
  obtain ⟨w, hw, hsub⟩ := hF2 w0 hw0
  have hew : e.iv.Sub w.iv := PP.A2.sub_trans hsub0 hsub
  have hwC : w.iv ≠ C := by
    intro heq
    apply hnot
    rw [hIe']
    exact clip_mono (heq ▸ hew)
  -- 3. the c1 test of the last round
  have hcl := (PP.A4d.cand_closed (cfgS F j) R2 C B hB2).2 w hw hwC
  apply hcl
  -- 4. the length bound
  obtain ⟨I, -, hsubI, hlenI⟩ := extent_len h hω L j q hgr
  have hcells : R2.cells = (F.runAt γ ω L j).2.cells := hI2.1
  have hd : R2.cells.Pairwise (fun c c' => ¬ c.Meets c') := by
    rw [hcells]; exact hWF.cells_disjoint
  obtain ⟨-, hq⟩ := (PP.A5c.cand_loop _ R2 hd C).1 B hB2
  rw [hcells] at hq
  obtain ⟨hBS, hlenS, -, -⟩ := PP.A4d.guard_facts F.par j (F.runAt γ ω L j).2 hWF
    (orc F γ ω L j) ((runExtra_of_legal h).adm L ω hω j) B hq
  rw [← hS] at hBS hlenS
  -- the points
  obtain ⟨y, hy⟩ := hmeet
  rw [Finset.mem_inter] at hy
  obtain ⟨x, hx⟩ := hne
  have hxb := hp.p2.sub q hx
  have hxe : x ∈ clip L e.iv := by rw [← hIe]; exact hx
  have hxe' := mem_clip.1 hxe
  have hxI := mem_clip.1 (hsubI hxb)
  have hyI := mem_clip.1 (hsubI hy.1)
  have hyS := mem_clip.1 hy.2
  have hgapZ := gap_le_of_points B S I w.iv hBS x y
    ⟨le_trans hew.1 hxe'.1, le_trans hxe'.2 hew.2⟩ hxI hyI hyS
  -- the constants
  show B.gap w.iv ≤ ⌊F.par.A * ((F.par.a (j + 1) : ℕ) : ℝ) ^ F.par.p⌋₊
  apply Nat.le_floor
  have ha1 : (1 : ℝ) ≤ F.par.a (j + 1) := by exact_mod_cast F.par.a_pos (j + 1)
  have hapow : (F.par.a (j + 1) : ℝ) ≤ (F.par.a (j + 1) : ℝ) ^ F.par.p := by
    conv_lhs => rw [← Real.rpow_one (F.par.a (j + 1) : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le ha1 F.par.p_gt.le
  have hA0 : 0 ≤ F.par.A := by have := F.par.A_gt; have := PP.A5Constants.G_pos F.par; linarith
  have hg : (B.gap w.iv : ℝ) ≤ I.len + S.len := by exact_mod_cast hgapZ
  calc (B.gap w.iv : ℝ) ≤ I.len + S.len := hg
    _ ≤ F.par.Corg * F.par.a (j + 1) + F.par.G * F.par.a (j + 1) := add_le_add hlenI hlenS
    _ = (F.par.G + F.par.Corg) * F.par.a (j + 1) := by ring
    _ ≤ F.par.A * F.par.a (j + 1) := mul_le_mul_of_nonneg_right hA (by linarith)
    _ ≤ F.par.A * (F.par.a (j + 1) : ℝ) ^ F.par.p := mul_le_mul_of_nonneg_left hapow hA0

/-- A triple of `births log` is a birth event of `log`. -/
theorem mem_births_log {log : List PP.Event} {b : Trip} (h : b ∈ births log) :
    PP.Event.birth b.1 b.2.1 b.2.2 ∈ log := by
  unfold births at h
  obtain ⟨ev, hev, hm⟩ := List.mem_filterMap.1 h
  cases ev with
  | birth C B S =>
    simp only [Option.some.injEq] at hm
    subst hm
    exact hev
  | stable x y => simp at hm
  | stopA x y => simp at hm
  | stopB x y => simp at hm
  | stopC1 x y => simp at hm
  | stopC2 x y => simp at hm
  | raise C => simp at hm

/-- **`IsoAt` at the canonical run**: at the births of the log of stage `j + 1`, on `passZ F γ ω L j`. -/
theorem isoAt_canon (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ) :
    IsoAt (F.Pr γ ω) (passZ F γ ω L j) (births (F.logAt γ ω L (j + 1))) := by
  intro b hb q hg h0 hm
  have hp := QPCI.passZ_pendInter h hω L j
  have hnz : ((passZ F γ ω L j).ori q).nz = true := by
    cases hz : ((passZ F γ ω L j).ori q).nz
    · exact absurd (hp.zero q hz) h0
    · rfl
  have hk : (passZ F γ ω L j).st.k = j + 1 := QPKeys.clock F γ ω L j
  have hg' : ((passZ F γ ω L j).st.pend.entry q).grade < (F.P γ).a (j + 2) := by
    have h2 := hg
    rw [hk] at h2
    exact h2
  exact ⟨hp.live q, isoBirth_run h hA hω L j (mem_births_log hb) q hg' hnz hm⟩

/-- **`QCInv.PendIso` at the canonical run** (any register argument `R'`), from `LegalRunHyp`,
`G + C_org ≤ A` and guard locality of the rule's rotations. -/
theorem pendIso_canon (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) {ω : Disorder} (hω : AJGood.UnitBox ω) (L j : ℕ)
    (R' : PP.Reg)
    (hrot : ∀ τ : TIx L (births (F.logAt γ ω L (j + 1))),
      MFI.SupportedOn (clip L ((births (F.logAt γ ω L (j + 1))).get τ.1).2.2)
        (sRot (F.Pr γ ω) (F.D L) (passZ F γ ω L j) (tC τ) (tB τ) : Op L)) :
    PendIso (F.Pr γ ω) (F.D L) (passZ F γ ω L j) R' (births (F.logAt γ ω L (j + 1))) :=
  pendIso_of_iso _ _ R' _ (F.D L)
    (fun q => ((QPCI.passZ_interWF h hω L j).j2.pend q).1) hrot (isoAt_canon h hA hω L j)

open QXFinal in
/-- **`IsoAt` at FIN's family** `FX ρ0 εx`, every `γ` in range (`G + C_org ≤ A`: `iso_const_T`). -/
theorem isoAt_FX (ρ0 : ℝ≥0) {εx γ : ℝ} (hγ : (FX ρ0 εx).InRange γ) {ω : Disorder}
    (hω : AJGood.UnitBox ω) (L j : ℕ) :
    IsoAt ((FX ρ0 εx).Pr γ ω) (passZ (FX ρ0 εx) γ ω L j)
      (births ((FX ρ0 εx).logAt γ ω L (j + 1))) :=
  isoAt_canon (legal_X ρ0 hγ) iso_const_T hω L j

end Canon

/-! ## 6. The provider run of a row -/

section Provider
variable {F : RuleFam} {γ C0 θ0 β' : ℝ} {K : Count.Consts} (par' : I1FRun.Params) {L : ℕ}
  (e : CD.Key) (r : RowKey)

/-- **(iv). `PendIso` at a step of the provider run of a row, from isolation at the canonical run and ONE
agreement hypothesis.** At the input `x`, history clock `k`, with `Z' = zR … x k` the state after the pass:
* `hsub`: the births of the local history at clock `k` are births of the canonical log of stage `j + 1` at the
  sample `ofBox e x`;
* `hk`: the two states are at the same PX clock;
* `hag`: `PendAgree` between `passZ F γ (ofBox e x) L j` and `Z'`;
* `hsup`: (J2).pend of `Z'`; `hrot`: the provider's rotations are supported on the guards.
Then `Tall` of the provider step (any register argument, any table modes) fixes every `LowStay` record. -/
theorem pendIso_provider (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C0 θ0 β' K)
    (hA : F.par.G + F.par.Corg ≤ F.par.A) (R : Prov L) (cn : TabMode) (x : coords e → ℝ)
    (hω : AJGood.UnitBox (ofBox e x)) (k j : ℕ) (R' : PP.Reg)
    (hsub : ∀ b ∈ birthsAt (decH r.1) k, b ∈ births (F.logAt γ (ofBox e x) L (j + 1)))
    (hk : (zR F par' γ L e r R cn x k).st.k = (passZ F γ (ofBox e x) L j).st.k)
    (hag : PendAgree (F.Pr γ (ofBox e x)) (passZ F γ (ofBox e x) L j)
      (zR F par' γ L e r R cn x k) (birthsAt (decH r.1) k))
    (hsup : ∀ q, MFI.SupportedOn
      ((zR F par' γ L e r R cn x k).st.part.phys ((zR F par' γ L e r R cn x k).st.pend.entry q).base)
      ((zR F par' γ L e r R cn x k).st.pend.entry q).op)
    (hrot : ∀ τ : TIx L (birthsAt (decH r.1) k),
      MFI.SupportedOn (clip L ((birthsAt (decH r.1) k).get τ.1).2.2)
        (R k ((birthsAt (decH r.1) k).get τ.1) (zR F par' γ L e r R cn x k) : Op L))
    (q : (zR F par' γ L e r R cn x k).st.pend.idx)
    (hq : LowStay (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x k) (birthsAt (decH r.1) k) q) :
    ((stepDataT (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x k) R' (birthsAt (decH r.1) k)
          (fun i => R k ((birthsAt (decH r.1) k).get i) (zR F par' γ L e r R cn x k))).Tall : Op L) *
        ((zR F par' γ L e r R cn x k).st.pend.entry q).op *
        star ((stepDataT (F.Pr γ (ofBox e x)) (zR F par' γ L e r R cn x k) R'
          (birthsAt (decH r.1) k)
          (fun i => R k ((birthsAt (decH r.1) k).get i) (zR F par' γ L e r R cn x k))).Tall : Op L) =
      ((zR F par' γ L e r R cn x k).st.pend.entry q).op :=
  pendIsoT_of_iso _ _ R' _ _ hsup hrot
    (isoAt_of_agree hk (liveAll_zR F par' γ L e r R cn x k)
      ((isoAt_canon h hA hω L j).mono hsub) hag) q hq

end Provider

end QCIso
