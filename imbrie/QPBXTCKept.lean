import imbrie.QPBXTermsCAsm
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXRec

/-! # QPBXTCKept · KEPT over `CLEx` (package TERMS-C, row C2)

`QPBXTC.KeptStmtC (Y : YRuleC F γ)` for every rule (`kept`), hence at `YRuleF3C` (`kept_F3`).

Route: the rows of `shellRows (toL τ)` are `mtrans (krows σ …)` for the tags `σ` of `τ`; every tag
of the root is a genuine run tag `sinfo`, hence `TagQ` (at most three row windows, window
`δ ≥ τ₀ ε^{κ·grade}`); this is transported through `texW` (`TQ`, `DSnd`), `toT`, `labelingsC`
and `toL`. Kept rows are nonzero after `mtrans`, so `rowF δ F ≤ max 1 |F|⁻¹`; erased rows have
`rowF δ F ≤ δ⁻¹ ≤ τ₀⁻¹ ε^{-κ n}`. The kept factor of the code is the product over the rows of the
record, a permutation of `keptRowsOf` (`hRecRowsCC`). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT

namespace QPBXTCKept

open QPBXTC

/-! ## 1. A tag predicate along the run -/

section TQ
variable {L : ℕ} (Q : SInfo L → Prop)

/-- Every shell node carries a tag satisfying `Q`. -/
def TQ : TEx L → Prop
  | .leaf _ _ => True
  | .pinch e => TQ e
  | .offd e => TQ e
  | .res _ e n sh _ => TQ e ∧ ∀ k : Fin n, TQ (sh k)
  | .conj _ e => TQ e
  | .word _ s m sh => TQ s ∧ ∀ k : Fin m, TQ (sh k)
  | .shell σ _ _ p n cs => Q σ ∧ TQ p ∧ ∀ k : Fin n, TQ (cs k)
  | .note _ e => TQ e

/-- `TQ` for all entries of a tagged ledger. -/
structure DSnd {Y : GState L} (e : TExP Y) : Prop where
  ord : ∀ i, TQ Q (e.ord i)
  pend : ∀ q, TQ Q (e.pend q)
  atom : ∀ a, TQ Q (e.atom a)

theorem dsnd_start (Y : GState L) : DSnd Q (TExP.start Y) :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ => trivial⟩

section Pass
variable (P : Params) (j : ℕ) {Y : GState L} {e : TExP Y} (he : DSnd Q e)
  (hQ : ∀ (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx), Q (sinfo P j Y i t))
include he hQ

theorem dsnd_tshExC (c : ℝ) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    TQ Q (tshExC P j e c i t) :=
  ⟨hQ i t, he.ord i, fun _ => he.atom _⟩

theorem dsnd_tshEx (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) : TQ Q (tshEx P j e i t) :=
  dsnd_tshExC Q P j he hQ _ i t

theorem dsnd_tshellEx (x : Weak.AccIx P Y.st) : TQ Q (tshellEx P j e x) :=
  dsnd_tshEx Q P j he hQ _ _

theorem dsnd_tresEx (i : Y.st.ord.idx) : TQ Q (tresEx P j e i) :=
  ⟨he.ord i, fun _ => dsnd_tshEx Q P j he hQ _ _⟩

theorem dsnd_tseedEx (s : Weak.Seed P Y.st) : TQ Q (tseedEx P j e s) := by
  obtain ⟨⟨i, κ⟩, hv⟩ := s
  cases κ
  · exact he.ord i
  · exact he.ord i
  · exact he.ord i
  · exact dsnd_tresEx Q P j he hQ i
  · exact he.ord i

theorem dsnd_twordEx (w : Weak.Word P Y.st) : TQ Q (twordEx P j e w) :=
  ⟨dsnd_tseedEx Q P j he hQ _, fun _ => dsnd_tshellEx Q P j he hQ _⟩

theorem dsnd_pass : DSnd Q (e.pass P j) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · show TQ Q (TEx.note _ (texPassOrd P j e x))
    rcases x with i | w
    · exact he.ord _
    · exact dsnd_twordEx Q P j he hQ _
  · show TQ Q (TEx.note _ (texPassPend P j e x))
    rcases x with ((q | i | w | w) | z)
    · exact he.pend q
    · exact dsnd_tresEx Q P j he hQ _
    · exact dsnd_twordEx Q P j he hQ _
    · exact ⟨he.pend _, fun _ => dsnd_tshellEx Q P j he hQ _⟩
    · exact ⟨dsnd_tresEx Q P j he hQ _, fun _ => dsnd_tshellEx Q P j he hQ _⟩
  · show TQ Q (TEx.note _ (texPassAtom P e x))
    rcases x with a | i
    · exact he.atom a
    · exact he.ord _

end Pass

theorem dsnd_step {Z : GState L} {e : TExP Z} (he : DSnd Q e) (g : GData Z) :
    DSnd Q (e.step g) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · show TQ Q (TEx.note _ (texStepOrd e g x))
    rcases x with i | q
    · exact he.ord _
    · exact he.pend _
  · exact he.pend _
  · show TQ Q (TEx.note _ (texStepAtom e g x))
    rcases x with j | τ
    · exact he.atom _
    · trivial

theorem dsnd_texW (P : Params) (par : PP.RegParams) (D : Diag L) (gate : GateRule L)
    (Y0 : GState L) (R0 : PP.Reg)
    (hQ : ∀ (j : ℕ) (i : (runStW P par D gate Y0 R0 j).1.st.ord.idx)
      (t : ShellIx (runStW P par D gate Y0 R0 j).1.st.aIdx),
        Q (sinfo P j (runStW P par D gate Y0 R0 j).1 i t)) :
    ∀ j, DSnd Q (texW P par D gate Y0 R0 j)
  | 0 => dsnd_start Q Y0
  | j + 1 => dsnd_step Q (dsnd_pass Q P j (dsnd_texW P par D gate Y0 R0 hQ j) (hQ j)) _

end TQ

/-- The run tag predicate: at most three row windows, positive window `δ ≥ τ₀ ε^{κ n}`. -/
def TagQ (F : RuleFam) (γ : ℝ) {L : ℕ} (σ : SInfo L) : Prop :=
  σ.wins.length ≤ 3 ∧ 0 < σ.δ ∧ (F.n γ).τ0 * (F.P γ).ε ^ ((F.P γ).κ * (σ.grade : ℝ)) ≤ σ.δ

theorem depths_length_le {ι : Type} (t : ShellIx ι) : (depths t).length ≤ 3 := by
  cases t <;> simp [depths]

/-- **Window data of the run** (the hypothesis behind `kept`; at `F3` it is `QUWt.window_F3`). -/
def WinRun (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (ω : Disorder) (L t : ℕ) (g : (St F γ ω L t).ord.idx),
    0 < Weak.win (F.Pr γ ω) (St F γ ω L t) g ∧
      (F.n γ).τ0 * (F.P γ).ε ^ ((F.P γ).κ * (((St F γ ω L t).ord.entry g).grade : ℝ)) ≤
        Weak.win (F.Pr γ ω) (St F γ ω L t) g

theorem tagQ_sinfo {F : RuleFam} {γ : ℝ} (hw : WinRun F γ) (ω : Disorder) (L j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) :
    TagQ F γ (sinfo (F.Pr γ ω) j (F.runAt γ ω L j).1 i t) := by
  refine ⟨?_, (hw ω L j i).1, (hw ω L j i).2⟩
  simp only [sinfo, List.length_map]
  exact depths_length_le t

theorem dsnd_texAt {F : RuleFam} {γ : ℝ} (hw : WinRun F γ) (ω : Disorder) (L j : ℕ) :
    DSnd (TagQ F γ) (texAt F γ ω L j) :=
  dsnd_texW (TagQ F γ) _ _ _ _ _ _ (fun j i t => tagQ_sinfo hw ω L j i t) j

theorem tq_texShellAt {F : RuleFam} {γ : ℝ} (hw : WinRun F γ) (ω : Disorder) (L j : ℕ)
    (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) :
    TQ (TagQ F γ) (texShellAt F γ ω L j i t) :=
  dsnd_tshExC (TagQ F γ) (F.Pr γ ω) j (dsnd_texAt hw ω L j)
    (fun i t => tagQ_sinfo hw ω L j i t) 1 i t

/-! ## 2. Transport to `CEx`, `CLEx`, `LEx` -/

section Transport
variable {L : ℕ} (Q : SInfo L → Prop)

/-- `TQ` for connector-exposing expressions (old subtrees are opaque). -/
def CQ : CEx L → Prop
  | .tex _ => True
  | .leaf _ _ => True
  | .pinch e => CQ e
  | .offd e => CQ e
  | .res _ e n sh _ => CQ e ∧ ∀ k : Fin n, CQ (sh k)
  | .conj _ e => CQ e
  | .word _ s m sh => CQ s ∧ ∀ k : Fin m, CQ (sh k)
  | .shell σ _ _ p n _ cs => Q σ ∧ CQ p ∧ ∀ k : Fin n, CQ (cs k)
  | .note _ e => CQ e

theorem cq_of_tq : ∀ e : CEx L, TQ Q (CEx.toT e) → CQ Q e
  | .tex _, _ => trivial
  | .leaf _ _, _ => trivial
  | .pinch e, h => cq_of_tq e h
  | .offd e, h => cq_of_tq e h
  | .res _ e _ sh _, h => ⟨cq_of_tq e h.1, fun k => cq_of_tq (sh k) (h.2 k)⟩
  | .conj _ e, h => cq_of_tq e h
  | .word _ s _ sh, h => ⟨cq_of_tq s h.1, fun k => cq_of_tq (sh k) (h.2 k)⟩
  | .shell _ _ _ p _ _ cs, h => ⟨h.1, cq_of_tq p h.2.1, fun k => cq_of_tq (cs k) (h.2.2 k)⟩
  | .note _ e, h => cq_of_tq e h

/-- Labeled monomials over `CEx` with `Q` tags. -/
def CLQ : CLEx L → Prop
  | .opq _ => True
  | .un k _ _ _ a => (match k with
      | .shell σ _ _ _ _ => Q σ
      | _ => True) ∧ CLQ a
  | .word _ _ _ _ a0 _ _ _ _ as => CLQ a0 ∧ ∀ k, CLQ (as k)
  | .shell σ _ _ _ _ _ a0 _ _ _ _ _ as => Q σ ∧ CLQ a0 ∧ ∀ k, CLQ (as k)

/-- Labeled monomials over `LEx` with `Q` tags. -/
def LQ : LEx L → Prop
  | .opq _ => True
  | .un k _ _ _ a => (match k with
      | .shell σ _ _ _ _ => Q σ
      | _ => True) ∧ LQ a
  | .word _ _ _ _ a0 _ _ _ _ as => LQ a0 ∧ ∀ k, LQ (as k)

theorem lq_toL : ∀ τ : CLEx L, CLQ Q τ → LQ Q (CLEx.toL τ)
  | .opq _, _ => trivial
  | .un _ _ _ _ a, h => ⟨h.1, lq_toL a h.2⟩
  | .word _ _ _ _ a0 _ _ _ _ as, h => ⟨lq_toL a0 h.1, fun k => lq_toL (as k) (h.2 k)⟩
  | .shell _ _ _ _ _ _ a0 _ _ _ _ _ as, h =>
      ⟨⟨h.1, lq_toL a0 h.2.1⟩, fun k => lq_toL (as k) (h.2.2 k)⟩

theorem labelingsC_clq (cut : QPBXM.Note L → Bool) :
    ∀ e : CEx L, CQ Q e → ∀ a ∈ labelingsC (stdPlanC cut) e, CLQ Q a
  | .tex e, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .leaf k X, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .res lg e n sh D, _, a, ha => by
      simp only [labelingsC, List.mem_singleton] at ha; subst ha; trivial
  | .pinch e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨trivial, labelingsC_clq cut e h b hb⟩
  | .offd e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨trivial, labelingsC_clq cut e h b hb⟩
  | .conj T e, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w, -, b, hb, rfl⟩ := ha
      exact ⟨trivial, labelingsC_clq cut e h b hb⟩
  | .note m e, h, a, ha => by
      by_cases hc : (stdPlanC cut).cut m = true
      · simp only [labelingsC, hc, ite_true, List.mem_singleton] at ha; subst ha; trivial
      · simp only [labelingsC, hc, Bool.false_eq_true, ite_false, List.mem_flatMap,
          List.mem_map] at ha
        obtain ⟨w, -, b, hb, rfl⟩ := ha
        exact ⟨trivial, labelingsC_clq cut e h b hb⟩
  | .word c s m sh, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨labelingsC_clq cut s h.1 a0 ha0, fun k => ?_⟩
      have hk := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      show CLQ Q (f k).2
      rw [← hfk]
      exact labelingsC_clq cut (sh k) (h.2 k) b hb
  | .shell σ c κ0 p n nums cs, h, a, ha => by
      simp only [labelingsC, List.mem_flatMap, List.mem_map] at ha
      obtain ⟨w0, -, a0, ha0, f, hf, rfl⟩ := ha
      refine ⟨h.1, labelingsC_clq cut p h.2.1 a0 ha0, fun k => ?_⟩
      have hk := mem_choices_iff hf k
      simp only [List.mem_flatMap, List.mem_map] at hk
      obtain ⟨w, -, b, hb, hfk⟩ := hk
      show CLQ Q (f k).2
      rw [← hfk]
      exact labelingsC_clq cut (cs k) (h.2.2 k) b hb

end Transport

theorem clq_root {F : RuleFam} {γ : ℝ} (hw : WinRun F γ) {L : ℕ} (cut : QPBXM.Note L → Bool)
    (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx) (t : ShellIx (St F γ ω L j).aIdx) :
    ∀ τ ∈ labelingsC (stdPlanC cut) (texShellAtC F γ ω L j i t), LQ (TagQ F γ) (CLEx.toL τ) := by
  intro τ hτ
  refine lq_toL _ τ (labelingsC_clq _ cut _ (cq_of_tq _ _ ?_) τ hτ)
  rw [toT_texShellAtC]
  exact tq_texShellAt hw ω L j i t

/-! ## 3. The shell rows of a sound term -/

theorem mtrans_ne_zero (val : KRow → ℝ) (l : List KRow) (hl : l.length ≤ 3) :
    ∀ h ∈ mtrans val l, val h ≠ 0 := by
  intro h hh
  match l, hl with
  | [], _ => simp [mtrans] at hh
  | [a], _ =>
      simp only [mtrans] at hh
      split_ifs at hh with h1
      · simp at hh
      · rw [List.mem_singleton] at hh
        subst hh
        assumption
  | [a, b], _ =>
      simp only [mtrans] at hh
      split_ifs at hh with h1 h2 h2 <;> simp at hh <;> (try rcases hh with rfl | rfl) <;>
        assumption
  | [a, b, c], _ =>
      simp only [mtrans] at hh
      have key : ∀ x ∈ ([a, b, c].filter fun h => decide (val h ≠ 0)), val x ≠ 0 := fun x hx => by
        simpa using (List.mem_filter.mp hx).2
      generalize ([a, b, c].filter fun h => decide (val h ≠ 0)) = f at hh key
      rcases f with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
      · simp at hh
      · have hx := key x (by simp)
        simp at hh
        subst hh; exact hx
      · have hx := key x (by simp)
        have hy := key y (by simp)
        simp at hh
        rcases hh with rfl | rfl | rfl
        · exact hx
        · exact hy
        · split_ifs <;> assumption
      · exact key h hh
  | _ :: _ :: _ :: _ :: _, hl => exact absurd hl (by simp only [List.length_cons]; omega)

variable {L : ℕ}

theorem krows_length (σ : SInfo L) (plusAt : ℕ → Config L) (z z' : Config L) :
    (krows σ plusAt z z').length = σ.wins.length := by
  simp [krows]

/-- The nodes of the rows of a sound term: sound tags and nonzero rows. -/
theorem shellRows_sound (Q : SInfo L → Prop) (hQ : ∀ σ, Q σ → σ.wins.length ≤ 3)
    (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ τ : LEx L, LQ Q τ → ∀ p ∈ shellRows plusAt val τ, Q p.1 ∧ ∀ h ∈ p.2, val h ≠ 0
  | .opq _, _, p, hp => by simp [shellRows] at hp
  | .un k S z z' a, hτ, p, hp => by
      simp only [shellRows, List.mem_append] at hp
      rcases hp with hp | hp
      · exact shellRows_sound Q hQ plusAt val a hτ.2 p hp
      · cases k with
        | shell σ c κ n cs =>
            simp only [List.mem_singleton] at hp
            subst hp
            refine ⟨hτ.1, ?_⟩
            exact mtrans_ne_zero val _ (by rw [krows_length]; exact hQ σ hτ.1)
        | _ => simp at hp
  | .word c S0 z0 z0' a0 m S z z' as, hτ, p, hp => by
      simp only [shellRows, List.mem_append, List.mem_flatten, List.mem_ofFn] at hp
      rcases hp with hp | ⟨l, ⟨k, rfl⟩, hp⟩
      · exact shellRows_sound Q hQ plusAt val a0 hτ.1 p hp
      · exact shellRows_sound Q hQ plusAt val (as k) (hτ.2 k) p hp

/-! ## 4. The row bound -/

section Bound
variable (F : RuleFam) (γ : ℝ)

/-- The erased factor of one row of grade `n`. -/
def eg (n : ℕ) : ℝ := ((F.n γ).τ0)⁻¹ * (F.P γ).ε ^ (-((F.P γ).κ * (n : ℝ)))

theorem rowF_le_eg (hε : 0 < (F.P γ).ε) (hτ : 0 < (F.n γ).τ0) (σ : SInfo L) (hσ : TagQ F γ σ)
    (x : ℝ) : QPBXW.rowF σ.δ x ≤ eg F γ σ.grade := by
  have h1 : QPBXW.rowF σ.δ x ≤ σ.δ⁻¹ := inv_anti₀ hσ.2.1 (le_max_right _ _)
  have h2 : σ.δ⁻¹ ≤ (((F.n γ).τ0) * (F.P γ).ε ^ ((F.P γ).κ * (σ.grade : ℝ)))⁻¹ :=
    inv_anti₀ (mul_pos hτ (Real.rpow_pos_of_pos hε _)) hσ.2.2
  refine h1.trans (h2.trans (le_of_eq ?_))
  rw [mul_inv, eg, Real.rpow_neg hε.le]

theorem eg_nonneg (hε : 0 < (F.P γ).ε) (hτ : 0 < (F.n γ).τ0) (n : ℕ) : 0 ≤ eg F γ n :=
  mul_nonneg (inv_pos.mpr hτ).le (Real.rpow_pos_of_pos hε _).le

/-- One node: its rows split by `keep`. -/
theorem node_bound (hε : 0 < (F.P γ).ε) (hτ : 0 < (F.n γ).τ0) (σ : SInfo L) (hσ : TagQ F γ σ)
    (val : KRow → ℝ) (keep : KRow → Bool) :
    ∀ l : List KRow, (∀ h ∈ l, val h ≠ 0) →
      (l.map fun h => QPBXW.rowF σ.δ (val h)).prod ≤
        ((l.filter keep).map fun h => max 1 |val h|⁻¹).prod *
          (QPBXY.eFac F γ ((l.filter fun h => !keep h).map fun _ => σ.grade))
  | [], _ => by simp [QPBXY.eFac]
  | a :: l, hl => by
      have ih := node_bound hε hτ σ hσ val keep l (fun h hh => hl h (List.mem_cons_of_mem _ hh))
      have hK : 0 ≤ ((l.filter keep).map fun h => max 1 |val h|⁻¹).prod :=
        List.prod_nonneg fun y hy => by
          obtain ⟨h, -, rfl⟩ := List.mem_map.mp hy
          exact zero_le_one.trans (le_max_left _ _)
      have hE := QPBXY.eFac_nonneg hε hτ ((l.filter fun h => !keep h).map fun _ => σ.grade)
      have hR : 0 ≤ QPBXW.rowF σ.δ (val a) := QUWt.rowF_nonneg σ.δ (val a)
      have hg : 0 ≤ max 1 |val a|⁻¹ := zero_le_one.trans (le_max_left _ _)
      have he : 0 ≤ eg F γ σ.grade := eg_nonneg F γ hε hτ _
      cases hk : keep a
      · simp only [List.map_cons, List.prod_cons, List.filter_cons, hk, Bool.false_eq_true,
          ite_false, Bool.not_false, ite_true, QPBXY.eFac]
        have hr := rowF_le_eg F γ hε hτ σ hσ (val a)
        have : ((l.filter fun h => !keep h).map fun _ => σ.grade).map
            (fun h : ℕ => ((F.n γ).τ0)⁻¹ * (F.P γ).ε ^ (-((F.P γ).κ * (h : ℝ)))) =
            (l.filter fun h => !keep h).map fun _ => eg F γ σ.grade := by
          rw [List.map_map]; rfl
        simp only [QPBXY.eFac] at ih
        calc _ ≤ eg F γ σ.grade * (((l.filter keep).map fun h => max 1 |val h|⁻¹).prod *
              ((((l.filter fun h => !keep h).map fun _ => σ.grade)).map
                (fun h : ℕ => ((F.n γ).τ0)⁻¹ * (F.P γ).ε ^ (-((F.P γ).κ * (h : ℝ))))).prod) :=
              mul_le_mul hr ih (List.prod_nonneg fun y hy => by
                obtain ⟨h, -, rfl⟩ := List.mem_map.mp hy
                exact (QUWt.rowF_nonneg _ _)) he
          _ = _ := by
              rw [this]
              simp only [eg]
              ring
      · simp only [List.map_cons, List.prod_cons, List.filter_cons, hk, ite_true, Bool.not_true,
          Bool.false_eq_true, ite_false]
        have hr : QPBXW.rowF σ.δ (val a) ≤ max 1 |val a|⁻¹ :=
          QUWt.rowF_le_keptFactor (hl a (List.mem_cons_self ..)) _
        calc _ ≤ max 1 |val a|⁻¹ * (((l.filter keep).map fun h => max 1 |val h|⁻¹).prod *
              QPBXY.eFac F γ ((l.filter fun h => !keep h).map fun _ => σ.grade)) :=
              mul_le_mul hr ih (List.prod_nonneg fun y hy => by
                obtain ⟨h, -, rfl⟩ := List.mem_map.mp hy
                exact (QUWt.rowF_nonneg _ _)) hg
          _ = _ := by ring

theorem eFac_append (ers ers' : List ℕ) :
    QPBXY.eFac F γ (ers ++ ers') = QPBXY.eFac F γ ers * QPBXY.eFac F γ ers' := by
  simp [QPBXY.eFac]

/-- The rows of a list of nodes. -/
theorem list_bound (hε : 0 < (F.P γ).ε) (hτ : 0 < (F.n γ).τ0) (val : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) :
    ∀ ps : List (SInfo L × List KRow), (∀ p ∈ ps, TagQ F γ p.1 ∧ ∀ h ∈ p.2, val h ≠ 0) →
      (ps.map fun p => (p.2.map fun h => QPBXW.rowF p.1.δ (val h)).prod).prod ≤
        ((ps.flatMap fun p => p.2.filter (keep p.1)).map fun h => max 1 |val h|⁻¹).prod *
          QPBXY.eFac F γ (ps.flatMap fun p => (p.2.filter fun h => !keep p.1 h).map fun _ => p.1.grade)
  | [], _ => by simp [QPBXY.eFac]
  | p :: ps, hps => by
      have ih := list_bound hε hτ val keep ps (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      have hp := hps p (List.mem_cons_self ..)
      have hn := node_bound F γ hε hτ p.1 hp.1 val (keep p.1) p.2 hp.2
      have hR : 0 ≤ (ps.map fun p => (p.2.map fun h => QPBXW.rowF p.1.δ (val h)).prod).prod :=
        List.prod_nonneg fun y hy => by
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
          exact List.prod_nonneg fun z hz => by
            obtain ⟨h, -, rfl⟩ := List.mem_map.mp hz
            exact QUWt.rowF_nonneg _ _
      have hKp : 0 ≤ ((p.2.filter (keep p.1)).map fun h => max 1 |val h|⁻¹).prod :=
        List.prod_nonneg fun y hy => by
          obtain ⟨h, -, rfl⟩ := List.mem_map.mp hy
          exact zero_le_one.trans (le_max_left _ _)
      have hEp := QPBXY.eFac_nonneg hε hτ
        ((p.2.filter fun h => !keep p.1 h).map fun _ => p.1.grade)
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
        List.prod_append, eFac_append]
      calc _ ≤ _ := mul_le_mul hn ih hR (mul_nonneg hKp hEp)
        _ = _ := by ring

end Bound

/-- **The rows of a sound term**: at most the kept factor of its kept rows times the erased factor. -/
theorem rowsAll_le {F : RuleFam} {γ : ℝ} (hε : 0 < (F.P γ).ε) (hτ : 0 < (F.n γ).τ0)
    (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool) (τ : LEx L)
    (h : LQ (TagQ F γ) τ) :
    QPBXY.rowsAll plusAt val τ ≤
      ((keptRowsOf plusAt val keep τ).map fun h => max 1 |val h|⁻¹).prod *
        QPBXY.eFac F γ (erasedOf plusAt val keep τ) :=
  list_bound F γ hε hτ val keep _ (shellRows_sound (TagQ F γ) (fun _ hσ => hσ.1) plusAt val τ h)

/-! ## 5. KEPT -/

/-- The kept factor is the product over the kept rows. -/
theorem keptFac_eq (F : RuleFam) (γ : ℝ) (L : ℕ) (ω : Disorder) (j : ℕ)
    (i : (St F γ ω L j).ord.idx) (T : QPT2Code.Term) :
    QPBX.keptFac F γ L ω j i T =
      (((QPBX.keptRows F γ L ω j i T).map fun h =>
        max 1 |QPT2RL.actRow F γ L ω h|⁻¹)).prod := by
  unfold QPBX.keptFac
  exact Fin.prod_univ_fun_getElem (QPBX.keptRows F γ L ω j i T)
    fun h => max 1 |QPT2RL.actRow F γ L ω h|⁻¹

/-- **KEPT over `CLEx`, for every rule** (given the window data of the run, `ε, τ₀ > 0`). -/
theorem kept {F : RuleFam} {γ : ℝ} (hw : WinRun F γ) (hε : 0 < (F.P γ).ε)
    (hτ : 0 < (F.n γ).τ0) (Y : YRuleC F γ) : KeptStmtC Y := by
  intro L ω j i t _ τ hτ'
  have hmem : τ ∈ labelingsC (stdPlanC (Y.cut L ω j i t)) (texShellAtC F γ ω L j i t) :=
    (List.mem_filter.mp hτ').1
  have hrows := rowsAll_le hε hτ (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
    (fun σ _ => Y.keep L ω j i t τ σ) (CLEx.toL τ) (clq_root hw (Y.cut L ω j i t) ω j i t τ hmem)
  have hperm := hRecRowsCC F γ L ω j i t (Y.cut L ω j i t) (fun σ _ => Y.keep L ω j i t τ σ)
    (pivRC Y L ω j i t) τ hmem
  have hk : QPBX.keptFac F γ L ω j i ((toLExpC Y).code L ω j i t τ) =
      (((keptRowsOf (plusRun F γ ω L) (QPT2RL.actRow F γ L ω)
        (fun σ _ => Y.keep L ω j i t τ σ) (CLEx.toL τ)).map fun h =>
          max 1 |QPT2RL.actRow F γ L ω h|⁻¹)).prod := by
    rw [keptFac_eq]
    exact (hperm.map _).prod_eq
  rw [hk]
  exact hrows

/-- **KEPT at `F3`'s rule** (Y's rule at `F3`, `θ = 2/3`). -/
theorem kept_F3 {P : DisorderLaw} {q : QXFinal3.Par} {γ : ℝ}
    (hγ : (QXFinal3.F3 P q).InRange γ) : KeptStmtC (YRuleF3C P q γ) :=
  kept (fun ω L t g => QUWt.window_F3 hγ ω L t g) (QXFinal.eps_X hγ).1 (QPConstEx.τT_pos _)
    (YRuleF3C P q γ)

end QPBXTCKept
