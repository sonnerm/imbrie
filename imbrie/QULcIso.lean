import imbrie.QULcFam
import imbrie.QLRun
import imbrie.I1ZRoster
import imbrie.I1ZDefs
import imbrie.I1YDefs
import imbrie.I1RLDefs
import imbrie.QULcWord
import imbrie.LR2Aux

/-! # QULcIso · the start's names AND VALUES inside `K` at two masks and two samples

Round of 2026-12-07 19:00, worker QULc. Log: `QU_LC_log.md`.

**Main theorem `h0_locEq`.** For one parameter record `P`, numerics `n`, offset `o`, label `plus`:
if every site of `K` lies in `Q`, the masks agree on the sites of `Λ` in `Q` (`LR.MaskAgree`), and the
samples agree on the blocks of `K` and, when `0 ∈ K` (or `L = 0`), on the boundary bond `J_{o−1}`
(`SampAgree`), then

  `QLRun.LocEq K (FC.fstartY P n μ ω o L plus) (FC.fstartY P n μ' ω' o L plus)`.

No margin: a name inside `K` is matched by its WORD (`QULcWord.Wd`), so its metadata (functions of
`Wd.rt`) agree, and its operator is `val` of the same word at the two samples, equal because the
word's box `Q(I)` = visit plus the left bond lies in the blocks of `K` (`agree_of_buf`: the booking's
one-site buffer covers the bond `J_{o+lo−1}`).

The correspondence follows `LR.LR2.locIso` (same subtypes, `sumSub`, `dPend`), with every
`transportP` taken over word keys instead of roster terms. -/

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace QULcIso

open MBL ImbrieModel PX PX.SB I1ZRoster I1ZDefs I1YDefs I1RLDefs QULcWord QULcFam PX.LR.LR2
open Birth.Geometry (Ival)
open Birth.Records (AgreeOn)
open Birth.Stage (Numerics Cutoff)

variable {L : ℕ}

/-! ## 1. Generic fiber lemmas -/

theorem feq_reindex2 {β α α' α₂ α₂' : Type} {V : β → Prop} {τ : α → β} {τ' : α' → β}
    {τ₂ : α₂ → β} {τ₂' : α₂' → β} (e : α₂ ≃ α) (he : ∀ a, τ (e a) = τ₂ a) (e' : α₂' ≃ α')
    (he' : ∀ a, τ' (e' a) = τ₂' a) (h : FEq V τ τ') : FEq V τ₂ τ₂' :=
  (feq_reindex e' he' (feq_reindex e he h).symm).symm

theorem feq_sub {β α α' : Type} {V : β → Prop} {τ : α → β} {τ' : α' → β} (h : FEq V τ τ')
    {p : α → Prop} {p' : α' → Prop} (q : β → Prop) (hp : ∀ a, p a ↔ q (τ a))
    (hp' : ∀ a, p' a ↔ q (τ' a)) :
    FEq V (fun a : {a // p a} => τ a.1) (fun a : {a // p' a} => τ' a.1) :=
  feq_reindex2 (Equiv.subtypeEquivRight hp) (fun _ => rfl) (Equiv.subtypeEquivRight hp')
    (fun _ => rfl) (h.subtype q)

theorem feq_of_fam_eq {V : Wd L → Prop} {F G F' G' : WFam L} (hF : F = F') (hG : G = G')
    (h : FEq V F'.term G'.term) : FEq V F.term G.term := by
  subst hF
  subst hG
  exact h

theorem OLW.length' {χ : Cutoff} {n : Numerics} {γ : ℝ} {ω : Disorder} {o : ℤ} :
    {ps : List (POrig L)} → {rs : List (ROrig L)} → (h : I1ZSkel.OL ps rs) → (ws : List (WOrig L)) →
      OLW χ n γ ω o h ws → ws.length = ps.length
  | _, _, .nil, [], _ => rfl
  | _, _, .nil, _ :: _, x => x.elim
  | _, _, .cons _ _ _ _, [], x => x.elim
  | _, _, .cons _ _ _ tl, _ :: ws, x => by
    simp only [List.length_cons, OLW.length' tl ws x.2.2]

/-! ## 2. The words behind the start's names -/

section Keys
variable (P : Params) (n : Numerics) (μ : ℤ → Bool) (ω : Disorder) (o : ℤ)

/-- The word run of the start. -/
abbrev wS : WSt L := wRun (SB.K P) μ o L (SB.K P)

/-- The word origins of the start. -/
abbrev wOs : List (WOrig L) := wPrun (SB.K P) μ o L (SB.K P)

theorem rt_wS : (wS P μ o).rt = FC.sOutYm P μ o L := rt_wRun _ μ o _

theorem val_wS : RunV P.χ n P.γ ω o (FC.outYm P n μ ω o L) (wS P μ o) :=
  val_wRun P.χ n P.γ ω o _ μ _

/-- The ordinary family of the start, lifted to words. -/
def ordLift : WLift P.χ n P.γ ω o (FC.ordFamYm P n μ ω o L) (ordFamR (FC.sOutYm P μ o L))
    (FC.ordIsoYm P n μ ω o L) (wOrdFam (wS P μ o)) :=
  WLift.add P.χ n P.γ ω o
    (WLift.ofList P.χ n P.γ ω o (FC.outRelYm P n μ ω o L).reg (wS P μ o).regular
      (val_wS P n μ ω o).reg (congrArg RState.regular (rt_wS P μ o)).symm)
    (tailLift P.χ n P.γ ω o (SB.K P) μ (SB.K P) (FC.outRelYm P n μ ω o L).tail)

/-- **The word of an ordinary name.** -/
def ordKey (i : (ordFamR (FC.sOutYm P μ o L)).idx) : Wd L :=
  (wOrdFam (wS P μ o)).term ((ordLift P n μ ω o).φ ((FC.ordIsoYm P n μ ω o L).e.symm i))

theorem ordKey_rt (i : (ordFamR (FC.sOutYm P μ o L)).idx) :
    (ordFamR (FC.sOutYm P μ o L)).term i = (ordKey P n μ ω o i).rt := by
  have h := (ordLift P n μ ω o).hG ((FC.ordIsoYm P n μ ω o L).e.symm i)
  rwa [Equiv.apply_symm_apply] at h

theorem ordKey_val (i : OrdIdxR (FC.sOutYm P μ o L)) :
    FC.ordTermYm P n μ ω o L i = val P.χ n P.γ ω o (ordKey P n μ ω o i.1) :=
  (ordLift P n μ ω o).hF _

theorem len_diag : (FC.sOutYm P μ o L).diagonal.length = (wS P μ o (L := L)).diagonal.length := by
  rw [← rt_wS P μ o]
  simp [WSt.rt]

/-- **The word of a positive atom.** -/
def posKey (i : Fin (FC.sOutYm P μ o L).diagonal.length) : Wd L :=
  (wS P μ o).diagonal.get (Fin.cast (len_diag P μ o) i)

theorem posKey_rt (i : Fin (FC.sOutYm P μ o L).diagonal.length) :
    (FC.sOutYm P μ o L).diagonal.get i = (posKey P μ o i).rt := by
  simp only [posKey, List.get_eq_getElem, Fin.val_cast]
  exact getElem_of_map_eq (congrArg RState.diagonal (rt_wS P μ o)).symm _ _ _

theorem posKey_val (i : PosIdxR (FC.sOutYm P μ o L)) :
    FC.posTermYm P n μ ω o L i = val P.χ n P.γ ω o (posKey P μ o i.1) := by
  simp only [FC.posTermYm, posKey, List.get_eq_getElem, Fin.val_cast]
  exact getElem_of_map_eq (val_wS P n μ ω o).diag _ _ _

/-- The origins of the start, lifted to word origins. -/
def olwS : OLW P.χ n P.γ ω o (FC.origOLYm P n μ ω o L) (wOs P μ o) :=
  olwRun P.χ n P.γ ω o (SB.K P) μ (SB.K P)

/-- The lift of a roster origin. -/
def oget (r : Fin (FC.sOrigsYm P μ o L).length) :=
  OLW.get P.χ n P.γ ω o (FC.origOLYm P n μ ω o L) (wOs P μ o) (olwS P n μ ω o)
    (FC.origIdxYm P n μ ω o L r)

/-- **The word origin of a roster origin.** -/
def oword (r : Fin (FC.sOrigsYm P μ o L).length) : WOrig L :=
  (wOs P μ o).get ⟨(FC.origIdxYm P n μ ω o L r).val, (oget P n μ ω o r).1⟩

theorem oword_seed (r : Fin (FC.sOrigsYm P μ o L).length) :
    ((FC.sOrigsYm P μ o L).get r).seed = (oword P n μ ω o r).seed.rt :=
  (oget P n μ ω o r).2.2.down.2.2.2

theorem oword_mem (r : Fin (FC.sOrigsYm P μ o L).length) : oword P n μ ω o r ∈ wOs P μ o :=
  List.get_mem _ _

include n ω in
theorem len_origs : (FC.sOrigsYm P μ o L).length = (wOs P μ o (L := L)).length :=
  (FC.origOLYm P n μ ω o L).length.symm.trans (OLW.length' _ _ (olwS P n μ ω o)).symm

theorem oword_eq (r : Fin (FC.sOrigsYm P μ o L).length) :
    oword P n μ ω o r = (wOs P μ o).get (finCongr (len_origs P n μ ω o) r) := by
  unfold oword
  congr 1

/-- **The word of a pending name** (a member of its origin's word family). -/
def famKey (r : Fin (FC.sOrigsYm P μ o L).length) (a : ((FC.sOrigsYm P μ o L).get r).fam.idx) :
    Wd L :=
  (oword P n μ ω o r).fam.term ((oget P n μ ω o r).2.1.φ
    (((FC.origOLYm P n μ ω o L).get (FC.origIdxYm P n μ ω o L r)).e.symm a))

theorem famKey_rt (r : Fin (FC.sOrigsYm P μ o L).length)
    (a : ((FC.sOrigsYm P μ o L).get r).fam.idx) :
    ((FC.sOrigsYm P μ o L).get r).fam.term a = (famKey P n μ ω o r a).rt := by
  have h := (oget P n μ ω o r).2.1.hG
    (((FC.origOLYm P n μ ω o L).get (FC.origIdxYm P n μ ω o L r)).e.symm a)
  have e := ((FC.origOLYm P n μ ω o L).get (FC.origIdxYm P n μ ω o L r)).e.apply_symm_apply a
  exact (congrArg ((FC.sOrigsYm P μ o L).get r).fam.term e).symm.trans h

theorem famKey_val (q : PendIdxR (FC.sOrigsYm P μ o L)) :
    FC.pendTermYm P n μ ω o L q = val P.χ n P.γ ω o (famKey P n μ ω o q.1 q.2.1) :=
  (oget P n μ ω o q.1).2.1.hF _

end Keys

/-! ## 3. The samples -/

/-- **The samples agree on the blocks of `K`** (offset `o`: field, transverse field and the bond
`J_{o+i}` of every site `i ∈ K`), and on the boundary bond `J_{o−1}` when `0 ∈ K` (for `L = 0` the
premise holds vacuously: the bare boundary atom then has empty support and lies in every `K`). -/
def SampAgree (K : Finset (Fin L)) (o : ℤ) (ω ω' : Disorder) : Prop :=
  (∀ i ∈ K, field ω (o + ((i : ℕ) : ℤ)) = field ω' (o + ((i : ℕ) : ℤ)) ∧
    transverse ω (o + ((i : ℕ) : ℤ)) = transverse ω' (o + ((i : ℕ) : ℤ)) ∧
    bond ω (o + ((i : ℕ) : ℤ)) = bond ω' (o + ((i : ℕ) : ℤ))) ∧
  ((∀ i : Fin L, (i : ℕ) = 0 → i ∈ K) → bond ω (o - 1) = bond ω' (o - 1))

/-- **A word whose booking lies in `K` reads the samples only where they agree.** -/
theorem agree_of_buf {K : Finset (Fin L)} {o : ℤ} {ω ω' : Disorder} (hs : SampAgree K o ω ω')
    (w : Wd L) (hb : (buf w.rt.visit : Finset (Fin L)) ⊆ K) :
    AgreeOn (Prefix.Inventory.box o w.rt.visit) ω ω' := by
  have h0 := rt_lo_nonneg w
  have h1 := rt_hi_le w
  have hhi : w.rt.visit.hi = w.rt.visit.lo + (w.rt.visit.span : ℤ) := rfl
  have hlh : w.rt.visit.lo ≤ w.rt.visit.hi := by omega
  have site : ∀ m : ℤ, ∀ hm0 : 0 ≤ m, ∀ hmL : m < L, w.rt.visit.lo ≤ m + 1 →
      m ≤ w.rt.visit.hi + 1 → (⟨m.toNat, by omega⟩ : Fin L) ∈ K := by
    intro m hm0 hmL hl hh
    apply hb
    rw [mem_buf]
    simp only [Int.toNat_of_nonneg hm0]
    exact ⟨hl, hh⟩
  refine ⟨fun x hx => ?_, fun k hk1 hk2 => ?_⟩
  · simp only [Prefix.Inventory.box, Ival.Mem, Ival.hi] at hx
    have hm := hs.1 _ (site (x - o) (by omega) (by omega) (by omega) (by omega))
    simp only [Int.toNat_of_nonneg (show 0 ≤ x - o by omega), add_sub_cancel] at hm
    exact ⟨hm.1, hm.2.1⟩
  · simp only [Prefix.Inventory.box, Ival.hi] at hk1 hk2
    by_cases hm : 0 ≤ k - o
    · have hb' := hs.1 _ (site (k - o) hm (by omega) (by omega) (by omega))
      simp only [Int.toNat_of_nonneg hm, add_sub_cancel] at hb'
      exact hb'.2.2
    · have hk : k = o - 1 := by omega
      subst hk
      refine hs.2 fun i hi => hb ?_
      rw [mem_buf]
      omega

/-- **A bare atom inside `K` is the same at the two samples.** -/
theorem bare_eq {K : Finset (Fin L)} {o : ℤ} {ω ω' : Disorder} (hs : SampAgree K o ω ω')
    (b : Fin L ⊕ Fin (L + 1)) (hb : bareSites b ⊆ K) : bareTerm ω' o b = bareTerm ω o b := by
  cases b with
  | inl i =>
    have hi : i ∈ K := hb (by simp [bareSites])
    simp only [bareTerm, (hs.1 i hi).1]
  | inr k =>
    by_cases hk : (k : ℕ) = 0
    · have e : bond ω (o + ((k : ℕ) : ℤ) - 1) = bond ω' (o + ((k : ℕ) : ℤ) - 1) := by
        rw [hk, Nat.cast_zero, add_zero]
        refine hs.2 fun i hi => hb ?_
        simp only [bareSites, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (hi.trans hk.symm)
      simp only [bareTerm, e]
    · have hk1 : (k : ℕ) - 1 < L := by have := k.isLt; omega
      have hmem : (⟨(k : ℕ) - 1, hk1⟩ : Fin L) ∈ K := by
        apply hb
        simp only [bareSites, Finset.mem_filter, Finset.mem_univ, true_and]
        left
        omega
      have e1 := (hs.1 _ hmem).2.2
      have e2 : o + (((k : ℕ) - 1 : ℕ) : ℤ) = o + ((k : ℕ) : ℤ) - 1 := by omega
      simp only [e2] at e1
      simp only [bareTerm, e1]

/-! ## 4. The fiber equivalences between the two starts -/

/-- The window test on words. -/
abbrev vW (L : ℕ) (Q : PP.Iv) : Wd L → Bool := fun w => vQ L Q w.rt

theorem hullW_vW (Q : PP.Iv) : HullW (vW L Q) := hullW_rt (hullOK_vQ Q)

theorem leaves_maskW {Q : PP.Iv} {o : ℤ} {μ μ' : ℤ → Bool} (hμ : LR.MaskAgree L Q o μ μ') :
    ∀ x ∈ wLeaves L, vW L Q x = true → μ (o + x.rt.visit.lo) = μ' (o + x.rt.visit.lo) := by
  intro x hx hv
  exact leaves_mask hμ x.rt (by rw [← rt_wLeaves L]; exact List.mem_map.mpr ⟨x, hx, rfl⟩) hv

section Two
variable (P : Params) (n : Numerics) {μ μ' : ℤ → Bool} (ω ω' : Disorder) {o : ℤ} {Q : PP.Iv}
  (hμ : LR.MaskAgree L Q o μ μ')
include hμ

theorem wRes_wS : wRes (vW L Q) (wS P μ o) = wRes (vW L Q) (wS P μ' o) :=
  wRes_wRun (hullW_vW Q) (SB.K P) (leaves_maskW hμ) (SB.K P)

theorem feqPosW : FEq (fun w => vW L Q w = true)
    (fun i : PosIdxY (FC.sOutYm P μ o L) => posKey P μ o i.1.1)
    (fun i : PosIdxY (FC.sOutYm P μ' o L) => posKey P μ' o i.1.1) := by
  have hR := wRes_wS P hμ
  have h0 := feq_list (v := vW L Q) (fun x => x) (fun x => x) (wS P μ o (L := L)).diagonal
    (wS P μ' o (L := L)).diagonal (by simpa [wRes] using congrArg WSt.diagonal hR)
  have h1 : FEq (fun w => vW L Q w = true)
      (fun i : Fin (FC.sOutYm P μ o L).diagonal.length => posKey P μ o i)
      (fun i : Fin (FC.sOutYm P μ' o L).diagonal.length => posKey P μ' o i) :=
    feq_reindex2 (finCongr (len_diag P μ o)) (fun _ => rfl) (finCongr (len_diag P μ' o))
      (fun _ => rfl) h0
  have h2 := feq_sub h1 (fun w => KeepZ w.rt)
    (p := fun i => KeepZ ((FC.sOutYm P μ o L).diagonal.get i))
    (p' := fun i => KeepZ ((FC.sOutYm P μ' o L).diagonal.get i))
    (fun i => by rw [posKey_rt]) (fun i => by rw [posKey_rt])
  exact feq_sub h2 (fun w => w.rt.wt ≠ 0)
    (p := fun i : PosIdxR (FC.sOutYm P μ o L) => (posRT _ i).wt ≠ 0)
    (p' := fun i : PosIdxR (FC.sOutYm P μ' o L) => (posRT _ i).wt ≠ 0)
    (fun i => by rw [posRT, posKey_rt]) (fun i => by rw [posRT, posKey_rt])

theorem feqOrdW : FEq (fun w => vW L Q w = true)
    (fun i : OrdIdxY (FC.sOutYm P μ o L) => ordKey P n μ ω o i.1.1)
    (fun i : OrdIdxY (FC.sOutYm P μ' o L) => ordKey P n μ' ω' o i.1.1) := by
  have h0 := feq_wOrdFam (hullW_vW Q) (wRes_wS P hμ)
  have h1 : FEq (fun w => vW L Q w = true) (ordKey P n μ ω o) (ordKey P n μ' ω' o) :=
    feq_reindex2 ((FC.ordIsoYm P n μ ω o L).e.symm.trans (ordLift P n μ ω o).φ) (fun _ => rfl)
      ((FC.ordIsoYm P n μ' ω' o L).e.symm.trans (ordLift P n μ' ω' o).φ) (fun _ => rfl) h0
  have h2 := feq_sub h1 (fun w => KeepZ w.rt)
    (p := fun i => KeepZ ((ordFamR (FC.sOutYm P μ o L)).term i))
    (p' := fun i => KeepZ ((ordFamR (FC.sOutYm P μ' o L)).term i))
    (fun i => by rw [ordKey_rt P n μ ω o]) (fun i => by rw [ordKey_rt P n μ' ω' o])
  exact feq_sub h2 (fun w => w.rt.wt ≠ 0)
    (p := fun i : OrdIdxR (FC.sOutYm P μ o L) => (ordRT _ i).wt ≠ 0)
    (p' := fun i : OrdIdxR (FC.sOutYm P μ' o L) => (ordRT _ i).wt ≠ 0)
    (fun i => by rw [ordRT, ordKey_rt P n μ ω o]) (fun i => by rw [ordRT, ordKey_rt P n μ' ω' o])

theorem feqOrigW : FEq (fun kk : ℕ × Wd L => vW L Q kk.2 = true)
    (fun r : OrigIdxY (FC.sOrigsYm P μ o L) => wokey (oword P n μ ω o r.1))
    (fun r : OrigIdxY (FC.sOrigsYm P μ' o L) => wokey (oword P n μ' ω' o r.1)) := by
  have h0 := feq_list (v := fun kk : ℕ × Wd L => vW L Q kk.2) wokey wokey (wOs P μ o (L := L))
    (wOs P μ' o (L := L)) (keys_wPrun (hullW_vW Q) (SB.K P) (leaves_maskW hμ) (SB.K P))
  have h1 : FEq (fun kk : ℕ × Wd L => vW L Q kk.2 = true)
      (fun r : Fin (FC.sOrigsYm P μ o L).length => wokey (oword P n μ ω o r))
      (fun r : Fin (FC.sOrigsYm P μ' o L).length => wokey (oword P n μ' ω' o r)) :=
    feq_reindex2 (finCongr (len_origs P n μ ω o)) (fun r => by rw [oword_eq])
      (finCongr (len_origs P n μ' ω' o)) (fun r => by rw [oword_eq]) h0
  exact feq_sub h1 (fun kk => kk.2.rt.wt ≠ 0)
    (p := fun r => ((FC.sOrigsYm P μ o L).get r).seed.wt ≠ 0)
    (p' := fun r => ((FC.sOrigsYm P μ' o L).get r).seed.wt ≠ 0)
    (fun r => by rw [oword_seed P n μ ω o]; rfl) (fun r => by rw [oword_seed P n μ' ω' o]; rfl)

omit hμ in
theorem feqFamW_of {r : Fin (FC.sOrigsYm P μ o L).length} {r' : Fin (FC.sOrigsYm P μ' o L).length}
    (hk : wokey (oword P n μ' ω' o r') = wokey (oword P n μ ω o r)) (hμ : LR.MaskAgree L Q o μ μ') :
    FEq (fun w => vW L Q w = true) (famKey P n μ ω o r) (famKey P n μ' ω' o r') := by
  obtain ⟨-, hf⟩ := wPrun_fam (SB.K P) μ o (SB.K P) _ (oword_mem P n μ ω o r)
  obtain ⟨-, hf'⟩ := wPrun_fam (SB.K P) μ' o (SB.K P) _ (oword_mem P n μ' ω' o r')
  simp only [wokey, Prod.mk.injEq] at hk
  have h0 : FEq (fun w => vW L Q w = true) (oword P n μ ω o r).fam.term
      (oword P n μ' ω' o r').fam.term := by
    refine feq_of_fam_eq hf hf' ?_
    rw [hk.1, hk.2]
    exact feq_wfamAt (hullW_vW Q) (SB.K P) (leaves_maskW hμ) _ _ (SB.K P)
  exact feq_reindex2
    ((((FC.origOLYm P n μ ω o L).get (FC.origIdxYm P n μ ω o L r)).e.symm.trans
      (oget P n μ ω o r).2.1.φ)) (fun _ => rfl)
    ((((FC.origOLYm P n μ' ω' o L).get (FC.origIdxYm P n μ' ω' o L r')).e.symm.trans
      (oget P n μ' ω' o r').2.1.φ)) (fun _ => rfl) h0

end Two

/-! ## 5. The correspondence with values -/

section Iso
variable (P : Params) (n : Numerics) {μ μ' : ℤ → Bool} (ω ω' : Disorder) {o : ℤ} (plus : Config L)
  {Q : PP.Iv} {K : Finset (Fin L)}
  (hK : ∀ i ∈ K, Q.lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ Q.hi) (hμ : LR.MaskAgree L Q o μ μ')

local notation "Y" => FC.fstartY P n μ ω o L plus
local notation "Y'" => FC.fstartY P n μ' ω' o L plus

/-! ### The support of a name as a predicate on its word -/

omit hK hμ in
theorem posSupp_iff (μ : ℤ → Bool) (ω : Disorder) (i : PosIdxY (FC.sOutYm P μ o L)) :
    aSupp (FC.fstartY P n μ ω o L plus) (.inr i) ⊆ K ↔ phiA K (posKey P μ o i.1.1).rt := by
  have e : (posRT _ i.1 : RT L) = (posKey P μ o i.1.1).rt := posKey_rt P μ o i.1.1
  rw [← e]
  exact ⟨fun h => ⟨i.1.2, h⟩, fun ⟨_, h⟩ => h⟩

omit hK hμ in
theorem ordSupp_iff (μ : ℤ → Bool) (ω : Disorder) (i : OrdIdxY (FC.sOutYm P μ o L)) :
    oSupp (FC.fstartY P n μ ω o L plus) i ⊆ K ↔ phiO K (ordKey P n μ ω o i.1.1).rt := by
  have e : (ordRT _ i.1 : RT L) = (ordKey P n μ ω o i.1.1).rt := ordKey_rt P n μ ω o i.1.1
  rw [← e]
  exact ⟨fun h => ⟨i.1.2, h⟩, fun ⟨_, h⟩ => h⟩

omit hK hμ in
theorem origSupp_iff (μ : ℤ → Bool) (ω : Disorder) (g : (FC.fstartY P n μ ω o L plus).geo.oIdx) :
    ((FC.fstartY P n μ ω o L plus).geo.origin g).I ⊆ K ∧
        ((FC.fstartY P n μ ω o L plus).geo.origin g).I.Nonempty ↔
      (buf (wokey (oword P n μ ω o g.1)).2.rt.visit : Finset (Fin L)) ⊆ K ∧
        (buf (wokey (oword P n μ ω o g.1)).2.rt.visit : Finset (Fin L)).Nonempty := by
  have e : ((FC.sOrigsYm P μ o L).get g.1).seed = (oword P n μ ω o g.1).seed.rt :=
    oword_seed P n μ ω o g.1
  show (buf ((FC.sOrigsYm P μ o L).get g.1).seed.visit : Finset (Fin L)) ⊆ K ∧
      (buf ((FC.sOrigsYm P μ o L).get g.1).seed.visit : Finset (Fin L)).Nonempty ↔ _
  rw [e]
  rfl

/-! ### Atoms -/

def ePosW : {i : PosIdxY (yOut P μ o L) // aSupp Y (.inr i) ⊆ K} ≃
    {i : PosIdxY (yOut P μ' o L) // aSupp Y' (.inr i) ⊆ K} :=
  transportP (feqPosW P hμ) (Φ := fun w => phiA K w.rt) (fun _ h => phiA_v hK h) _ _
    (posSupp_iff P n plus μ ω) (posSupp_iff P n plus μ' ω')

theorem ePosW_key (i : {i : PosIdxY (yOut P μ o L) // aSupp Y (.inr i) ⊆ K}) :
    posKey P μ' o (ePosW P n ω ω' plus hK hμ i).1.1.1 = posKey P μ o i.1.1.1 := by
  have h := transportP_val (feqPosW P hμ) (Φ := fun w => phiA K w.rt) (fun _ h => phiA_v hK h) _ _
    (posSupp_iff P n plus μ ω) (posSupp_iff P n plus μ' ω') i
  exact h

theorem ePosW_rt (i : {i : PosIdxY (yOut P μ o L) // aSupp Y (.inr i) ⊆ K}) :
    posRT _ (ePosW P n ω ω' plus hK hμ i).1.1 = posRT _ i.1.1 := by
  rw [posRT, posRT, posKey_rt, posKey_rt, ePosW_key]

def eAtomW : ASub K Y ≃ ASub K Y' :=
  (sumSub (fun j => aSupp Y j ⊆ K)).trans ((Equiv.sumCongr (Equiv.subtypeEquivRight fun _ => Iff.rfl)
    (ePosW P n ω ω' plus hK hμ)).trans (sumSub (fun j => aSupp Y' j ⊆ K)).symm)

theorem eAtomW_kind (j : ASub K Y) :
    eraseρ ((Y').st.atom (eAtomW P n ω ω' plus hK hμ j).1).kind = eraseρ ((Y).st.atom j.1).kind := by
  obtain ⟨a | i, h⟩ := j
  · rfl
  · exact congrArg eraseρ (posKind_congr (ePosW_rt P n ω ω' plus hK hμ ⟨i, h⟩))

theorem eAtomW_book (j : ASub K Y) :
    (Y').st.part.phys ((Y').st.atom (eAtomW P n ω ω' plus hK hμ j).1).book =
      (Y).st.part.phys ((Y).st.atom j.1).book := by
  obtain ⟨a | i, h⟩ := j
  · rfl
  · exact congrArg (fun t : RT L => (Partition.single L).phys (buf t.visit))
      (ePosW_rt P n ω ω' plus hK hμ ⟨i, h⟩)

/-! ### Ordinary records -/

def eOrdW : OSub K Y ≃ OSub K Y' :=
  transportP (feqOrdW P n ω ω' hμ) (Φ := fun w => phiO K w.rt) (fun _ h => phiO_v hK h) _ _
    (ordSupp_iff P n plus μ ω) (ordSupp_iff P n plus μ' ω')

theorem eOrdW_key (i : OSub K Y) :
    ordKey P n μ' ω' o (eOrdW P n ω ω' plus hK hμ i).1.1.1 = ordKey P n μ ω o i.1.1.1 := by
  have h := transportP_val (feqOrdW P n ω ω' hμ) (Φ := fun w => phiO K w.rt) (fun _ h => phiO_v hK h)
    _ _ (ordSupp_iff P n plus μ ω) (ordSupp_iff P n plus μ' ω') i
  exact h

theorem eOrdW_rt (i : OSub K Y) :
    ordRT _ (eOrdW P n ω ω' plus hK hμ i).1.1 = ordRT _ i.1.1 := by
  rw [ordRT, ordRT, ordKey_rt P n μ' ω' o, ordKey_rt P n μ ω o, eOrdW_key]

/-! ### Origins -/

def eOrigW : GSub K Y ≃ GSub K Y' :=
  transportP (feqOrigW P n ω ω' hμ) (Φ := fun kk : ℕ × Wd L =>
      (buf kk.2.rt.visit : Finset (Fin L)) ⊆ K ∧ (buf kk.2.rt.visit : Finset (Fin L)).Nonempty)
    (fun _ h => vQ_of_buf hK h.2 h.1) _ _ (origSupp_iff P n plus μ ω) (origSupp_iff P n plus μ' ω')

theorem eOrigW_key (g : GSub K Y) :
    wokey (oword P n μ' ω' o (eOrigW P n ω ω' plus hK hμ g).1.1) = wokey (oword P n μ ω o g.1.1) :=
  transportP_val (feqOrigW P n ω ω' hμ) (Φ := fun kk : ℕ × Wd L =>
      (buf kk.2.rt.visit : Finset (Fin L)) ⊆ K ∧ (buf kk.2.rt.visit : Finset (Fin L)).Nonempty)
    (fun _ h => vQ_of_buf hK h.2 h.1) _ _ (origSupp_iff P n plus μ ω) (origSupp_iff P n plus μ' ω') g

theorem eOrigW_seed (g : GSub K Y) :
    ((FC.sOrigsYm P μ' o L).get (eOrigW P n ω ω' plus hK hμ g).1.1).seed =
      ((FC.sOrigsYm P μ o L).get g.1.1).seed := by
  rw [oword_seed P n μ' ω' o, oword_seed P n μ ω o]
  exact congrArg (fun kk : ℕ × Wd L => kk.2.rt) (eOrigW_key P n ω ω' plus hK hμ g)

/-! ### Pending records -/

omit hμ in
theorem fibSupp_iff (μ : ℤ → Bool) (ω : Disorder) (r : Fin (FC.sOrigsYm P μ o L).length)
    (x : RT L) (hx : x = ((yOrigs P μ o L).get r).seed) (a : ((FC.sOrigsYm P μ o L).get r).fam.idx) :
    (KeepZ ((yOrigs P μ o L).get r).seed ∧ (((yOrigs P μ o L).get r).fam.term a).wt ≠ 0 ∧
        (Partition.single L).phys (buf (((yOrigs P μ o L).get r).fam.term a).visit) ⊆ K) ↔
      phiP K x (famKey P n μ ω o r a).rt := by
  subst hx
  rw [← famKey_rt]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, pt_yPrun _ μ o _ _ (List.get_mem _ _) a, h2, h3⟩,
    fun ⟨h1, _, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

def fibW (g : GSub K Y) :
    FibT (yOrigs P μ o L) K g.1.1 ≃ FibT (yOrigs P μ' o L) K (eOrigW P n ω ω' plus hK hμ g).1.1 :=
  transportP (feqFamW_of P n ω ω' (eOrigW_key P n ω ω' plus hK hμ g) hμ)
    (Φ := fun w : Wd L => phiP K ((yOrigs P μ o L).get g.1.1).seed w.rt) (fun _ h => phiP_v hK h) _ _
    (fibSupp_iff P n (K := K) μ ω g.1.1 ((yOrigs P μ o L).get g.1.1).seed rfl)
    (fibSupp_iff P n (K := K) μ' ω' (eOrigW P n ω ω' plus hK hμ g).1.1
      ((yOrigs P μ o L).get g.1.1).seed (eOrigW_seed P n ω ω' plus hK hμ g).symm)

theorem fibW_key (g : GSub K Y) (a : FibT (yOrigs P μ o L) K g.1.1) :
    famKey P n μ' ω' o (eOrigW P n ω ω' plus hK hμ g).1.1 (fibW P n ω ω' plus hK hμ g a).1 =
      famKey P n μ ω o g.1.1 a.1 :=
  transportP_val (feqFamW_of P n ω ω' (eOrigW_key P n ω ω' plus hK hμ g) hμ)
    (Φ := fun w : Wd L => phiP K ((yOrigs P μ o L).get g.1.1).seed w.rt) (fun _ h => phiP_v hK h) _ _
    (fibSupp_iff P n (K := K) μ ω g.1.1 ((yOrigs P μ o L).get g.1.1).seed rfl)
    (fibSupp_iff P n (K := K) μ' ω' (eOrigW P n ω ω' plus hK hμ g).1.1
      ((yOrigs P μ o L).get g.1.1).seed (eOrigW_seed P n ω ω' plus hK hμ g).symm) a

def ePendW : PSub K Y ≃ PSub K Y' :=
  (dPend P n μ ω o plus K).trans ((Equiv.sigmaCongr (eOrigW P n ω ω' plus hK hμ)
    (fibW P n ω ω' plus hK hμ)).trans (dPend P n μ' ω' o plus K).symm)

theorem ePendW_key (q : PSub K Y) :
    famKey P n μ' ω' o (ePendW P n ω ω' plus hK hμ q).1.1.1 (ePendW P n ω ω' plus hK hμ q).1.1.2.1 =
      famKey P n μ ω o q.1.1.1 q.1.1.2.1 :=
  fibW_key P n ω ω' plus hK hμ (PSub.orig q) ((dPend P n μ ω o plus K q).2)

theorem ePendW_rt (q : PSub K Y) :
    pendRT _ (ePendW P n ω ω' plus hK hμ q).1.1 = pendRT _ q.1.1 := by
  rw [pendRT, pendRT, famKey_rt P n μ' ω' o, famKey_rt P n μ ω o, ePendW_key]

theorem ePendW_seed (q : PSub K Y) :
    ((yOrigs P μ' o L).get (ePendW P n ω ω' plus hK hμ q).1.1.1).seed =
      ((yOrigs P μ o L).get q.1.1.1).seed :=
  eOrigW_seed P n ω ω' plus hK hμ (PSub.orig q)

/-! ### The relation -/

/-- **The start's names inside `K ⊆ Q` correspond, word by word.** -/
def locIsoW : LocIso K Y Y' where
  k_eq := rfl
  cells := fun _ _ _ => Iff.rfl
  plus := fun _ _ => rfl
  ea := eAtomW P n ω ω' plus hK hμ
  ea_kind := eAtomW_kind P n ω ω' plus hK hμ
  ea_book := eAtomW_book P n ω ω' plus hK hμ
  eo := eOrdW P n ω ω' plus hK hμ
  eo_grade := fun i => congrArg RT.deg (eOrdW_rt P n ω ω' plus hK hμ i)
  eo_anchor := fun i => rlo_congr (eOrdW_rt P n ω ω' plus hK hμ i)
    (eOrdW P n ω ω' plus hK hμ i).1.1.2 i.1.1.2
  eo_weight := fun i => congrArg (fun t : RT L => (t.wt : ℝ)) (eOrdW_rt P n ω ω' plus hK hμ i)
  eo_book := fun i => congrArg (fun t : RT L => (Partition.single L).phys (buf t.visit))
    (eOrdW_rt P n ω ω' plus hK hμ i)
  ep := ePendW P n ω ω' plus hK hμ
  ep_grade := fun q => congrArg RT.deg (ePendW_rt P n ω ω' plus hK hμ q)
  ep_anchor := fun q => rlo_congr (ePendW_seed P n ω ω' plus hK hμ q)
    (ePendW P n ω ω' plus hK hμ q).1.1.2.2 q.1.1.2.2
  ep_weight := fun q => congrArg (fun t : RT L => (t.wt : ℝ)) (ePendW_rt P n ω ω' plus hK hμ q)
  ep_book := fun q =>
    congrArg (fun t : RT L => (Partition.single L).phys (buf t.visit))
      (ePendW_rt P n ω ω' plus hK hμ q)
  ep_base := fun q =>
    congrArg (fun t : RT L => (Partition.single L).phys (buf t.visit))
      (ePendW_rt P n ω ω' plus hK hμ q)
  eg := eOrigW P n ω ω' plus hK hμ
  eg_I := fun g => congrArg (fun t : RT L => (buf t.visit : Finset (Fin L)))
    (eOrigW_seed P n ω ω' plus hK hμ g)
  eg_n := fun g => congrArg RT.deg (eOrigW_seed P n ω ω' plus hK hμ g)
  eg_live := fun _ => rfl
  ep_orig := fun _ => rfl

/-! ### The values -/

theorem valAgreeW (hs : SampAgree K o ω ω') : I1RPVal.ValAgree (locIsoW P n ω ω' plus hK hμ) where
  atom := by
    rintro ⟨a | i, h⟩
    · exact bare_eq hs a (fun x hx => h (Finset.mem_union_right _ hx))
    · show (FC.posTermYm P n μ' ω' o L (ePosW P n ω ω' plus hK hμ ⟨i, h⟩).1.1).value =
        (FC.posTermYm P n μ ω o L i.1).value
      rw [posKey_val, posKey_val, ePosW_key]
      have hb : (buf (posKey P μ o i.1.1).rt.visit : Finset (Fin L)) ⊆ K := by
        intro x hx
        apply h
        apply Finset.mem_union_left
        show x ∈ (Partition.single L).phys (buf (posRT _ i.1).visit)
        rw [phys_buf, posRT, posKey_rt]
        exact hx
      rw [val_eq_of_agree P.χ n P.γ ω o (agree_of_buf hs _ hb)]
  ord := by
    intro i
    show (FC.ordTermYm P n μ' ω' o L (eOrdW P n ω ω' plus hK hμ i).1.1).value =
      (FC.ordTermYm P n μ ω o L i.1.1).value
    rw [ordKey_val, ordKey_val, eOrdW_key]
    have hb : (buf (ordKey P n μ ω o i.1.1.1).rt.visit : Finset (Fin L)) ⊆ K := by
      intro x hx
      apply i.2
      apply Finset.mem_insert_of_mem
      show x ∈ (Partition.single L).phys (buf (ordRT _ i.1.1).visit)
      rw [phys_buf, ordRT, ordKey_rt P n μ ω o]
      exact hx
    rw [val_eq_of_agree P.χ n P.γ ω o (agree_of_buf hs _ hb)]
  pend := by
    intro q
    show (FC.pendTermYm P n μ' ω' o L (ePendW P n ω ω' plus hK hμ q).1.1).value =
      (FC.pendTermYm P n μ ω o L q.1.1).value
    rw [famKey_val, famKey_val, ePendW_key]
    have hb : (buf (famKey P n μ ω o q.1.1.1 q.1.1.2.1).rt.visit : Finset (Fin L)) ⊆ K := by
      intro x hx
      apply q.2.1
      apply book_sub_pSupp
      show x ∈ (Partition.single L).phys (buf (pendRT _ q.1.1).visit)
      rw [phys_buf, pendRT, famKey_rt P n μ ω o]
      exact hx
    rw [val_eq_of_agree P.χ n P.γ ω o (agree_of_buf hs _ hb)]

end Iso

/-- **`h0` for the canonical formal starts at two masks and two samples** (one parameter record):
the names AND the values inside `K` agree when every site of `K` lies in `Q`, the masks agree on
`Q ∩ Λ`, and the samples agree on the blocks of `K` (and on `J_{o−1}` when `0 ∈ K`). No margin. -/
theorem h0_locEq (P : Params) (n : Numerics) {μ μ' : ℤ → Bool} {ω ω' : Disorder} {o : ℤ}
    (plus : Config L) {Q : PP.Iv} {K : Finset (Fin L)}
    (hK : ∀ i ∈ K, Q.lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ Q.hi) (hμ : LR.MaskAgree L Q o μ μ')
    (hs : SampAgree K o ω ω') :
    QLRun.LocEq K (FC.fstartY P n μ ω o L plus) (FC.fstartY P n μ' ω' o L plus) :=
  ⟨locIsoW P n ω ω' plus hK hμ, valAgreeW P n ω ω' plus hK hμ hs⟩

end QULcIso
