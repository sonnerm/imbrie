import imbrie.QPGhERun
import imbrie.QUDom
import imbrie.QPRun
import imbrie.QUO2aRun
import imbrie.I1RLDefs
import imbrie.QLRun
import imbrie.QCIso
import imbrie.QPFRowPend
import imbrie.QPFRowRing
import imbrie.QPT2CatDef
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPT2Code

/-! # QPGhEIso · the ghost filter is invisible inside an agreement box with an isolated run; `IsoCls` from a
Type II twin of `LowPendIn`

Round 2 of 2026-12-08, task 1/2 of `QA_ROADMAP.md` §4. Log: `QP_GHE_log.md`.

State level, generic in the boxes. `Z` is a state of the REAL run (isolated at its births: `QCIso.isoAt_canon`,
proved for the canonical run), `Z'` a state of the class run, `LocEq K Z Z'` root locality's relation on a box
`K` (Dan's `ivmid2` gives it on `Km k` for the class run at the class sample, from `ClsStepB`).

* **`iso_rec_of_locEq`**: a low nonzero pending record of `Z'` LYING IN `K` whose extent meets the guard of a
  class tested birth satisfies the isolation clause (live origin inside `C`), as soon as the real state is
  isolated at a list containing the class's tested births.
* **`locEq_setPend`**: changing pending operators only off `K` keeps `LocEq K`.
* **`locEq_zeroBad_of_iso`** (*the filter is invisible inside the agreement box*): `LocEq K Z Z'` and the
  real isolation give `LocEq K Z (zeroBad P' bs' Z')`. So the ghost-free class run is as good a second run for
  root locality as the class run itself: whatever the filter removes lies outside every agreement box.
  This is the direct comparison of `QA_ROADMAP` §5.1 item 1 at one clock; it needs NO reach statement.
* **`isoAt_of_lowPend`**: with Dan's `QUDom.LowPendIn` for the CLASS state on `K` (the Type II twin of D5),
  the class state is isolated (`IsoCls` at one clock).
* `LowPendClsStmt` (frozen) and **`isoCls_of_lowPend`**: `IsoClsStmt` from per-clock agreement with an isolated
  real state and `LowPendClsStmt`.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QUO2aRun I1RLDefs QLRun QCIso QPFRowPend
  QPFRowRing QPT2Cat QPT2Cover QPT2Code

namespace QPGhE

variable {L : ℕ}

/-! ## 1. One record -/

section Rec
variable {P P' : PX.Params} {Z Z' : GState L} {K : Finset (Fin L)} {bs bs' : List Trip}

/-- **The isolation clause for a class record lying in the agreement box**, transported from the real state. -/
theorem iso_rec_of_locEq (h : LocEq K Z Z') (hiso : IsoAt P Z bs) (hsub : ∀ b ∈ bs', b ∈ bs)
    (hb : P'.b = P.b) {b : Trip} (hbm : b ∈ bs') (q' : Z'.st.pend.idx) (hs : pSupp Z' q' ⊆ K)
    (hne : (Z'.ori q').I.Nonempty) (hg : (Z'.st.pend.entry q').grade < P'.b Z'.st.k)
    (h0 : (Z'.st.pend.entry q').op ≠ 0)
    (hm : (Z'.st.part.phys (Z'.st.pend.entry q').base ∩ clip L b.2.2).Nonempty) :
    Z'.geo.live (Z'.orig q') = true ∧ (Z'.ori q').I ⊆ clip L b.1 := by
  obtain ⟨e, hv⟩ := h
  set Q : PSub K Z := e.ep.symm ⟨q', hs, hne⟩ with hQdef
  have hQ : e.ep Q = ⟨q', hs, hne⟩ := Equiv.apply_symm_apply _ _
  have h1 := hv.pend Q
  have h2 := e.ep_grade Q
  have h3 := e.ep_base Q
  have h4 := e.eg_I (PSub.orig Q)
  have h5 := e.eg_live (PSub.orig Q)
  have ho := e.ep_orig Q
  rw [ho] at h4 h5
  rw [hQ] at h1 h2 h3 h4 h5
  -- the real record
  have hk := e.k_eq
  have hg' : (Z.st.pend.entry Q.1).grade < P.b Z.st.k := by
    have : (Z'.st.pend.entry q').grade < P.b Z.st.k := by rw [← hk, ← hb]; exact hg
    rw [← h2]; exact this
  have h0' : (Z.st.pend.entry Q.1).op ≠ 0 := by rw [← h1]; exact h0
  have hm' : (Z.st.part.phys (Z.st.pend.entry Q.1).base ∩ clip L b.2.2).Nonempty := by
    rw [← h3]; exact hm
  obtain ⟨hl, hI⟩ := hiso b (hsub b hbm) Q.1 hg' h0' hm'
  refine ⟨?_, ?_⟩
  · have : Z'.geo.live (Z'.orig q') = Z.geo.live (Z.orig Q.1) := h5
    rw [this]; exact hl
  · have : (Z'.ori q').I = (Z.ori Q.1).I := h4
    rw [this]; exact hI

end Rec

/-! ## 2. The filter inside the agreement box -/

section Filter

/-- The identity bijection between `Z` and `Z` with its pending operators replaced (no metadata changes). -/
def isoSetPend (K : Finset (Fin L)) (Z : GState L) (A : Z.st.pend.idx → Op L) :
    LocIso K Z (setPend Z A) where
  k_eq := rfl
  cells := fun _ _ _ => Iff.rfl
  plus := fun _ _ => rfl
  ea := Equiv.refl _
  ea_kind := fun _ => rfl
  ea_book := fun _ => rfl
  eo := Equiv.refl _
  eo_grade := fun _ => rfl
  eo_anchor := fun _ => rfl
  eo_weight := fun _ => rfl
  eo_book := fun _ => rfl
  ep := Equiv.refl _
  ep_grade := fun _ => rfl
  ep_anchor := fun _ => rfl
  ep_weight := fun _ => rfl
  ep_book := fun _ => rfl
  ep_base := fun _ => rfl
  eg := Equiv.refl _
  eg_I := fun _ => rfl
  eg_n := fun _ => rfl
  eg_live := fun _ => rfl
  ep_orig := fun _ => rfl

/-- **Changing pending operators only off `K` keeps `LocEq K`** (the identity bijection). -/
theorem locEq_setPend (K : Finset (Fin L)) (Z : GState L) (A : Z.st.pend.idx → Op L)
    (hA : ∀ q, pSupp Z q ⊆ K → (Z.ori q).I.Nonempty → A q = (Z.st.pend.entry q).op) :
    LocEq K Z (setPend Z A) :=
  ⟨isoSetPend K Z A, ⟨fun _ => rfl, fun _ => rfl, fun q => hA q.1 q.2.1 q.2.2⟩⟩

variable {P P' : PX.Params} {Z Z' : GState L} {K : Finset (Fin L)} {bs bs' : List Trip}

/-- **Inside the agreement box the ghost filter removes nothing**: every bad record of the class state lying in
`K` is already zero. -/
theorem bad_zero_of_locEq (h : LocEq K Z Z') (hiso : IsoAt P Z bs) (hsub : ∀ b ∈ bs', b ∈ bs)
    (hb : P'.b = P.b) (q' : Z'.st.pend.idx) (hs : pSupp Z' q' ⊆ K) (hne : (Z'.ori q').I.Nonempty)
    (hq : Bad P' Z' bs' q') : (Z'.st.pend.entry q').op = 0 := by
  by_contra h0
  obtain ⟨hg, b, hbm, hm, hno⟩ := hq
  exact hno (iso_rec_of_locEq h hiso hsub hb hbm q' hs hne hg h0 hm)

/-- **The filter is invisible inside the agreement box**: `LocEq K Z Z'` with the real state isolated at a list
containing the class's tested births gives `LocEq K Z (zeroBad P' bs' Z')`. -/
theorem locEq_zeroBad_of_iso (h : LocEq K Z Z') (hiso : IsoAt P Z bs) (hsub : ∀ b ∈ bs', b ∈ bs)
    (hb : P'.b = P.b) : LocEq K Z (zeroBad P' bs' Z') := by
  refine QPLR.locEq_trans h (locEq_setPend K Z' _ fun q hs hne => ?_)
  by_cases hq : Bad P' Z' bs' q
  · simp only [hq, ↓reduceIte]
    exact (bad_zero_of_locEq h hiso hsub hb q hs hne hq).symm
  · simp only [hq, ↓reduceIte]

/-- The same for the class state against its own filtered copy. -/
theorem locEq_self_zeroBad (h : LocEq K Z Z') (hiso : IsoAt P Z bs) (hsub : ∀ b ∈ bs', b ∈ bs)
    (hb : P'.b = P.b) : LocEq K Z' (zeroBad P' bs' Z') :=
  locEq_setPend K Z' _ fun q hs hne => by
    by_cases hq : Bad P' Z' bs' q
    · simp only [hq, ↓reduceIte]
      exact (bad_zero_of_locEq h hiso hsub hb q hs hne hq).symm
    · simp only [hq, ↓reduceIte]

/-- **`IsoCls` at one clock from the Type II twin of `LowPendIn`**: if every low nonzero class record meeting a
class tested guard lies in the agreement box, the class state is isolated. -/
theorem isoAt_of_lowPend (h : LocEq K Z Z') (hiso : IsoAt P Z bs) (hsub : ∀ b ∈ bs', b ∈ bs)
    (hb : P'.b = P.b) (hin : QUDom.LowPendIn P' Z' bs' K) : IsoAt P' Z' bs' := by
  intro b hbm q' hg h0 hm
  obtain ⟨hs, hne⟩ := hin b hbm q' hg h0 hm
  exact iso_rec_of_locEq h hiso hsub hb hbm q' hs hne hg h0 hm

end Filter

/-! ## 3. `IsoCls` from per-clock data -/

section Cls
variable {T : T2Par} {F : RuleFam} {γ : ℝ}

/-- The class's state at clock `k` at the class sample of a record (the completed pass of `frun`). -/
abbrev zCls (T : T2Par) (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (e : CD.Key) (c : T2Class) (k : ℕ) :
    GState L :=
  FC.wPassC T.fp (wpar T F γ (ext (QuC e) ω)) (frun T F γ L (Qu e) c (ext (QuC e) ω) k)

/-- **FROZEN: the agreement data of the class run at the class sample** on a box family `A`: at every clock a
real state isolated at a list containing the class's tested births, with the same `b`-schedule, and root
locality's relation on `A k` between it and the class state. (Dan's `ivmid2` gives the relation on `Km k`
against the full run's formal pass state; isolation of that state at the births of its clock is
`QCIso.isoAt_canon` transported along Theorem A: unverified here.) -/
def AgreeIsoStmt (T : T2Par) (X : ActualBX F γ)
    (A : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t, ∀ k,
      ∃ (P : PX.Params) (Z : GState L) (bs : List Trip), IsoAt P Z bs ∧
        (∀ b ∈ tstCls (toClass p.2) k, b ∈ bs) ∧
        (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P.b = P.b ∧
        LocEq (A L ω j (key F γ ω L j i) (toClass p.2) k) Z
          (zCls T F γ L ω (key F γ ω L j i) (toClass p.2) k)

/-- **FROZEN: the Type II twin of `LowPendIn` (D5)** on a box family `A`: at the class sample of every record and
every clock, every low nonzero pending record of the class state whose extent meets a class tested guard lies in
`A k`. -/
def LowPendClsStmt (T : T2Par) (X : ActualBX F γ)
    (A : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t, ∀ k,
      QUDom.LowPendIn (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P
        (zCls T F γ L ω (key F γ ω L j i) (toClass p.2) k) (tstCls (toClass p.2) k)
        (A L ω j (key F γ ω L j i) (toClass p.2) k)

/-- **`IsoCls` from the agreement data and the Type II twin of `LowPendIn`.** -/
theorem isoCls_of_lowPend {X : ActualBX F γ}
    {A : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (hA : AgreeIsoStmt T X A) (hL : LowPendClsStmt T X A) : IsoClsStmt T X := by
  intro L ω j i t hf p hp k
  obtain ⟨P, Z, bs, hiso, hsub, hb, hloc⟩ := hA L ω j i t hf p hp k
  exact isoAt_of_lowPend hloc hiso hsub hb (hL L ω j i t hf p hp k)

/-- **Without any reach statement**: the agreement data alone make the ghost-free class state agree with the
real state on `A k` at every clock (the filter is invisible in the box). -/
theorem locEq_zeroCls_of_agree {X : ActualBX F γ}
    {A : (L : ℕ) → Disorder → ℕ → CD.Key → T2Class → ℕ → Finset (Fin L)}
    (hA : AgreeIsoStmt T X A) :
    ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
      (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t → ∀ p ∈ recs X L ω j i t, ∀ k,
        LocEq (A L ω j (key F γ ω L j i) (toClass p.2) k)
          (zCls T F γ L ω (key F γ ω L j i) (toClass p.2) k)
          (zeroBad (wpar T F γ (ext (QuC (key F γ ω L j i)) ω)).P (tstCls (toClass p.2) k)
            (zCls T F γ L ω (key F γ ω L j i) (toClass p.2) k)) := by
  intro L ω j i t hf p hp k
  obtain ⟨P, Z, bs, hiso, hsub, hb, hloc⟩ := hA L ω j i t hf p hp k
  exact locEq_self_zeroBad hloc hiso hsub hb

end Cls

end QPGhE
