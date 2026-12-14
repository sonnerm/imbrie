import imbrie.QRCSDShape
import imbrie.QRCLSCls

/-! # QRCSDGate · gate (b): the pad leaf from the crossing-domination conclusion, ties included

Log: `QR_CSD_log.md` §2. `QR_ADVISOR.md` §9 (3)(b): the consumer lemma `CollarStripPad s` from CD_s with a
NON-STRICT comparison must compile before CD_s is attacked; ties bind.

CD_s^Rel's conclusion, read at the atoms of clock `t` (budget `G = a_{t+2} − 1`, which every atom present at clock
`t` meets), is the **window domination** `DomSet`: every site `z` of the window `[lo e, hi e + 1]` (H8 cap) at which
a local atom acts has a witness site `w` with `dS z ≤ dS w` (non-strict: a TIE `dS z = dS w` is allowed). The witness
sites are `QRCLS.wSites` (hull of `B_τ` and the witness's assigned bookings, plus stored cells meeting it; proved
inside `clip S_τ`, `QRCLS.wSites_sub_tS`).

* `DomSet`, `ExtSet`, `WinSet`; `stripAt_of_reach` (generic, one state): from the domination and the exterior
  clause (sites outside the window lie in `K ∪ freeDec`) the strip holds at that state, **ties included**: the
  witness sites lie in the interval `clip S_τ`, which also contains a site of `B_τ` (outward of the collar), so every
  dominated site lies between two sites of `clip S_τ`.
* `CDRelAtomPt s` (Type I / M12 point form) and `ExtPt s`; **`collarStripPad_of_cdAtom`**.
* Class form, any filter family: `CDRelAtomCls s fl`, `ExtCls s fl`, **`clsStripPadG_of_cdAtom`** (instances at
  `flCf` and `flId` are the same lemma at those `fl`).

**Verdict (gate (b)): positive.** A tie gives the `SupportedOn (clip (tS τ) ∪ …)` conclusion. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical

namespace QRCSD

open MBL ImbrieModel PX PX.PW PX.RS I1OpStep I1OpRun I1WRun QPRun QPT1Def QPT1Price QPRLT1
  QUZ QPConstEx QXFinal3 QPT2Cat QPT2Cover QPT2Code QPRLT2
open Finset

variable {L : ℕ}

/-! ## 1. The site sets -/

/-- **Window domination by the witness sites `W`** (CD_s's conclusion, non-strict): window sites `z` with a witness
site `w`, `dS z ≤ dS w`. -/
def DomSet (s : Side) (e : CD.Key) (W : Finset (Fin L)) : Finset (Fin L) :=
  univ.filter fun z => InWin s e (z.val : ℤ) ∧ ∃ w ∈ W, dS s e (z.val : ℤ) ≤ dS s e (w.val : ℤ)

/-- The sites outside the window (`< lo e` or `> hi e + 1`). -/
def ExtSet (s : Side) (e : CD.Key) : Finset (Fin L) := univ.filter fun z => ¬ InWin s e (z.val : ℤ)

/-- The sites of the window. -/
def WinSet (s : Side) (e : CD.Key) : Finset (Fin L) := univ.filter fun z => InWin s e (z.val : ℤ)

/-! ## 2. Support algebra -/

theorem supp_inter {S T : Finset (Fin L)} {A : Op L} (hS : MFI.SupportedOn S A) (hT : MFI.SupportedOn T A) :
    MFI.SupportedOn (S ∩ T) A := by
  intro j hj P
  by_cases h : j ∈ S
  · exact hT j (fun h' => hj (Finset.mem_inter.2 ⟨h, h'⟩)) P
  · exact hS j h P

theorem supp_mono {S T : Finset (Fin L)} {A : Op L} (h : MFI.SupportedOn S A) (hST : S ⊆ T) :
    MFI.SupportedOn T A := fun j hj P => h j (fun h' => hj (hST h')) P

/-! ## 3. Geometry: a dominated site lies between two sites of the witness interval -/

/-- A non-table atom assigned to `B` has a booking cell meeting `clip L B`; in particular `clip L B ≠ ∅`. -/
theorem clipB_nonempty {Z : GState L} {B : PP.Iv} {a : Z.st.aIdx} (ha : AsgAtom Z B a)
    (hnt : ¬ (Z.st.atom a).IsTable) : (clip L B).Nonempty := by
  unfold AsgAtom at ha
  revert ha
  cases hk : (Z.st.atom a).kind with
  | table K ρ => exact absurd ⟨K, ρ, hk⟩ hnt
  | bare src =>
    intro ha
    obtain ⟨c, -, z, hz⟩ := ha
    exact ⟨z, (Finset.mem_inter.1 hz).2⟩
  | pos p x α I0 =>
    intro ha
    obtain ⟨c, -, z, hz⟩ := ha
    exact ⟨z, (Finset.mem_inter.1 hz).2⟩

/-- **The tie lemma.** If the witness sites `W` lie in `clip L I` and contain a site of `B` (which lies outward of
the collar of side `s`), every site of `DomSet s e W` lies in `clip L I`, ties `dS z = dS w` included. -/
theorem domSet_sub {s : Side} {e : CD.Key} {B I : PP.Iv} {W : Finset (Fin L)} (hpad : padBeyond s e B)
    (hW : W ⊆ clip L I) {b : Fin L} (hb : b ∈ clip L B) (hbW : b ∈ W) : DomSet s e W ⊆ clip L I := by
  intro z hz
  obtain ⟨hwin, w, hw, hle⟩ := (Finset.mem_filter.1 hz).2
  have hbn := dS_neg_of_padBeyond hpad (mem_clip.1 hb)
  have hbI := mem_clip.1 (hW hbW)
  have hwI := mem_clip.1 (hW hw)
  have h0 := hwin.1
  rw [mem_clip]
  cases s <;> simp only [dS] at hbn hle h0 <;> constructor <;> omega

/-- **Gate (b), one state.** Window domination by witness sites inside `clip L I` that contain a site of `B`, plus
the exterior clause, give the strip at the state. Non-strict: ties suffice. -/
theorem stripAt_of_reach {Z : GState L} {e : CD.Key} {s : Side} {B I : PP.Iv} {K W : Finset (Fin L)}
    (hpad : padBeyond s e B) (hW : W ⊆ clip L I) (hBW : clip L B ⊆ W)
    (hreach : ∀ a : Z.st.aIdx, AsgAtom Z B a → ¬ (Z.st.atom a).IsTable →
      MFI.SupportedOn (((DomSet s e W ∪ ExtSet s e) ∪ K) ∪ QRCov.freeDec Z e) (Z.st.atom a).op)
    (hext : ∀ a : Z.st.aIdx, AsgAtom Z B a → ¬ (Z.st.atom a).IsTable →
      MFI.SupportedOn ((WinSet s e ∪ K) ∪ QRCov.freeDec Z e) (Z.st.atom a).op) :
    StripAt Z e B (clip L I ∪ K) := by
  intro a ha hnt
  obtain ⟨b, hb⟩ := clipB_nonempty ha hnt
  have hD := domSet_sub hpad hW hb (hBW hb)
  refine supp_mono (supp_inter (hreach a ha hnt) (hext a ha hnt)) ?_
  intro z hz
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 hz
  simp only [Finset.mem_union] at h1 h2 ⊢
  rcases h2 with (hwin | hK) | hF
  · rcases h1 with ((hd | hx) | hK) | hF
    · exact Or.inl (Or.inl (hD hd))
    · exact absurd (Finset.mem_filter.1 hwin).2 (Finset.mem_filter.1 hx).2
    · exact Or.inl (Or.inr hK)
    · exact Or.inr hF
  · exact Or.inl (Or.inr hK)
  · exact Or.inr hF

/-- The witness sites contain the clipped birth interval (the hull contains `B`). -/
theorem clip_sub_wSites (Z : GState L) (R : PP.Reg) (B : PP.Iv) : clip L B ⊆ QRCLS.wSites Z R B := by
  refine subset_trans ?_ Finset.subset_union_left
  apply clip_mono
  unfold hullS
  split_ifs
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨le_rfl, le_rfl⟩

/-! ## 4. The Type I / M12 point form -/

section Pt
variable (Crec : QRPC.ConstRec) [QRPC.Adm Crec]

/-- **CD_s^Rel read at the atoms of clock `t`** (point form): at every pad birth `τ` of side `s`, every local
non-table atom assigned to `τ` acts, inside the window, only on sites dominated (non-strictly) by the witness sites
of `B_τ` at clock `t`; outside the window it is unconstrained here (`ExtSet`). This is the conclusion of the
record-level `CDRelStmt` (`QRCSDStmt`) at `G = a_{t+2} − 1`, transported to clock `t` (the bridge, `QR_CSD_log.md`
§6). -/
def CDRelAtomPt (s : Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j →
    ∀ y : coords e → ℝ, QRCSP.PtD (F3g Crec P q) par' γ L e r y →
    ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn (((DomSet s e (QRCLS.wSites (FC.wPassC par' (WT (F3g Crec P q) par' γ ω)
              (runT (F3g Crec P q) par' γ L ω μ H t)) (runT (F3g Crec P q) par' γ L ω μ H t).F (tB τ)) ∪
              ExtSet s e) ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- **The exterior clause (H8 cap, H2)** (point form): at a pad birth of side `s`, a local non-table atom assigned to
`τ` acts outside the window only at `KmB` or decoupled free sites. Outward of the pad collar these are singleton
free cells in the pad setting; beyond the opposite collar it is EdgeReads-type (OPEN at clocks `≥ 1`,
`QR_CSM_log.md` H8). -/
def ExtPt (s : Side) (P : DisorderLaw) (q : Par) (par' : I1FRun.Params) (γ : ℝ) : Prop :=
  ∀ L e (r : RowKey) ω H μ j, RowWit (F3g Crec P q) par' γ L e r ω H μ j →
    ∀ y : coords e → ℝ, QRCSP.PtD (F3g Crec P q) par' γ L e r y →
    ∀ t ≤ jOf (F3g Crec P q).par e, 1 ≤ t →
      ∀ (τ : TIx L (birthsAt (decH r.1) t))
        (i : (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.aIdx),
        padBeyond s e (tB τ) →
        ¬ (boxS (F3g Crec P q).bp ((F3g Crec P q).P γ) 0 L (t + 1) (I1VCompose.tS τ)).sites ⊆ resBox e →
        AsgAtom (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) (tB τ) i →
        ¬ ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).IsTable →
        MFI.SupportedOn ((WinSet s e ∪ QUFinP.KmBg Crec P q 833 0 L e j t) ∪
            QRCov.freeDec (QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t) e)
          ((QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t).st.atom i).op

/-- **Gate (b), point form: the pad leaf from CD_s^Rel's atom-level conclusion and the exterior clause.** -/
theorem collarStripPad_of_cdAtom {s : Side} {P : DisorderLaw} {q : Par} {par' : I1FRun.Params} {γ : ℝ}
    (hcd : CDRelAtomPt Crec s P q par' γ) (hext : ExtPt Crec s P q par' γ) : CollarStripPad Crec s P q par' γ := by
  intro L e r ω H μ j hW y hy t ht ht1 τ i hpad hb ha hnt
  have hst := stripAt_of_reach (Z := QUGCdStmt.passD (F3g Crec P q) par' γ L e r ((F3g Crec P q).D L) y t)
    (K := QUFinP.KmBg Crec P q 833 0 L e j t) hpad (QRCLS.wSites_sub_tS hW τ) (clip_sub_wSites _ _ _)
    (fun a ha' hnt' => hcd L e r ω H μ j hW y hy t ht ht1 τ a hpad hb ha' hnt')
    (fun a ha' hnt' => hext L e r ω H μ j hW y hy t ht ht1 τ a hpad hb ha' hnt')
  exact hst i ha hnt

end Pt

/-! ## 5. The class form, any filter family -/

section Cls
open QRD3B

/-- **CD_s^Rel at the atoms, class form, filter family `fl`** (both class states). -/
def CDRelAtomCls (s : Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (fl : FlFam) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → ∀ τ : TIx L (birthsAt c.hist k), padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
      (∀ a : (ZCg T F γ fl L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ fl L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ fl L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (((DomSet s (key F γ ω L j i) (QRCLS.witSites T F γ L ω j k (tB τ)) ∪
            ExtSet s (key F γ ω L j i)) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZCg T F γ fl L ω j i c k) (key F γ ω L j i))
          ((ZCg T F γ fl L ω j i c k).st.atom a).op) ∧
      (∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn (((DomSet s (key F γ ω L j i) (QRCLS.witSites T F γ L ω j k (tB τ)) ∪
            ExtSet s (key F γ ω L j i)) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i))
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).op)

/-- **The exterior clause, class form, filter family `fl`.** -/
def ExtCls (s : Side) (T : T2Par) (F : RuleFam) (γ : ℝ) (r0 cp : ℕ) (fl : FlFam) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx),
    1 ≤ j → CapFail F γ L ω j i t → ∀ c : T2Class, LocData F γ L ω j (key F γ ω L j i) c →
      ∀ k < j + 1, 1 ≤ k → ∀ τ : TIx L (birthsAt c.hist k), padBeyond s (key F γ ω L j i) (tB τ) →
        ¬ clip L (I1VCompose.tS τ) ⊆ QRCov.KmC F γ r0 cp L ω j i c k →
      (∀ a : (ZCg T F γ fl L ω j i c k).st.aIdx, AsgAtom (ZCg T F γ fl L ω j i c k) (tB τ) a →
        ¬ ((ZCg T F γ fl L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((WinSet s (key F γ ω L j i) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (ZCg T F γ fl L ω j i c k) (key F γ ω L j i))
          ((ZCg T F γ fl L ω j i c k).st.atom a).op) ∧
      (∀ a : (QRCov.ZF T F γ L ω j i c k).st.aIdx, AsgAtom (QRCov.ZF T F γ L ω j i c k) (tB τ) a →
        ¬ ((QRCov.ZF T F γ L ω j i c k).st.atom a).IsTable →
        MFI.SupportedOn ((WinSet s (key F γ ω L j i) ∪ QRCov.KmC F γ r0 cp L ω j i c k) ∪
            QRCov.freeDec (QRCov.ZF T F γ L ω j i c k) (key F γ ω L j i))
          ((QRCov.ZF T F γ L ω j i c k).st.atom a).op)

/-- **Gate (b), class form, every filter family** (the `F3g Crec` instance; `wSites` inside `clip S_τ` through the
actual run's row witness, as `QRCLSG.clsStripG_of_cellCoverg`). At `fl = flCf` this is the pad leaf of
`QRCL.ClsStrip` (option (e)); at `fl = flId` that of route C. -/
theorem clsStripPadG_of_cdAtom {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw) (q : Par) {γ : ℝ}
    (hγ : (F3g Crec P q).InRange γ) {s : Side} {r0 cp : ℕ} {fl : FlFam}
    (hcd : CDRelAtomCls s (T3g Crec P q) (F3g Crec P q) γ r0 cp fl)
    (hext : ExtCls s (T3g Crec P q) (F3g Crec P q) γ r0 cp fl) :
    ClsStripPadG s (T3g Crec P q) (F3g Crec P q) γ r0 cp fl := by
  intro L ω j i t hj hf c hcd' k hk hk1
  have hleg := QUDRFin.legal_F3g P q hγ
  have hτ : 0 < (F3g Crec P q).bp.τ0 := QPConstEx.τT_pos P.densityBound
  have hW := QPD4.rowWit_canon (par' := (T3g Crec P q).fp) hleg hτ (T3g Crec P q).fp.ϑ_one (L := L) hf.1 j
    (e := key (F3g Crec P q) γ ω L j i) (j := j) rfl ∅ ∅
  have hsub : ∀ τ : TIx L (birthsAt c.hist k),
      QRCLS.witSites (T3g Crec P q) (F3g Crec P q) γ L ω j k (tB τ) ⊆ clip L (I1VCompose.tS τ) := fun τ =>
    QRCLS.wSites_sub_tS_of_mem hW τ (QRCLS.cls_mem_hR hcd' (List.get_mem _ _))
  refine ⟨fun τ hpad hK => ?_, fun τ hpad hK => ?_⟩
  · exact stripAt_of_reach hpad (hsub τ) (clip_sub_wSites _ _ _)
      (hcd L ω j i t hj hf c hcd' k hk hk1 τ hpad hK).1 (hext L ω j i t hj hf c hcd' k hk hk1 τ hpad hK).1
  · exact stripAt_of_reach hpad (hsub τ) (clip_sub_wSites _ _ _)
      (hcd L ω j i t hj hf c hcd' k hk hk1 τ hpad hK).2 (hext L ω j i t hj hf c hcd' k hk hk1 τ hpad hK).2

end Cls

end QRCSD
