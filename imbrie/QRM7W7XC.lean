import imbrie.QRM7W7XB
import imbrie.QRM7W7K
import imbrie.QRM7W7XA
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QXFinal3
import imbrie.QPBXTCCertYC
import imbrie.QPBXTCCls
import imbrie.QPClsWin
import imbrie.QPBXTCLinkCore
import imbrie.QPBXTCLinkF3
import imbrie.QRL6
import imbrie.QUBxTree

/-! # QRM7W7XC · the navigation induction `w7x_nav` over `ShOX`, `W7NoInside`, `W7AntiStmt`, `budZspanR_F3gX`

New file; no existing file edited. See `QR_M7_W7NAV_log.md`.

**Abstract part (§1-§3).** For a tree `T`, root expression `R`, cut `c`, stop predicate `Stop`, grade `G`:
`W7xH` bundles the three facts about the cut (a crowd occurrence is cut; a note matched at a stop with grade `< G`
is cut; a stop at a split vertex is a stop at its child). `w7x_nav`: an uncut occurrence `ShOX c e p q σ'` of a
shell, with `TM y e`, the colleague shape `W7xCS b e` and `sub T p = some y`, sits at a `gcons` node of `T` at `q`
with `σ'.clock < b` (so never strictly inside a crowd leaf), and no shell occurrence `s` whose principal vertex
`s ++ [0]` is a stop of grade `< G` has `s ++ [0] <+: q` (`W7xAnti`).

**Instance (§4-§6).** At `F3g`, from `SpineStmt` (for the crowd cut) and `CapFail`: `w7x_noInside`,
`w7x_anti` (with `W7OwnStop`), `budZspanR_F3gX`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop QXFinal3

namespace QRM7

open PX.FH QPBXTCCertYC QPBXTCCls QPClsWin QPBXTCLink QRL6 QUBxTree

variable {L : ℕ}

/-! ## 1. Prefix lemmas and the forgetful map -/

theorem w7x_shOG_pf {l : List (CEx L)} {p q : List ℕ} {σ : SInfo L} (h : ShOG l p q σ) : p <+: q :=
  @ShOG.rec L (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q)
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (List.prefix_refl _) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ h

theorem w7x_shOC_pf {l : List (CEx L)} {p q : List ℕ} {σ : SInfo L} (h : ShOC l p q σ) : p <+: q :=
  @ShOC.rec L (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q) (fun _ p q _ _ => p <+: q)
    (fun _ ih => ih) (fun _ ih => ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (List.prefix_refl _) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    (fun _ ih => (List.prefix_append _ _).trans ih) (fun _ ih => (List.prefix_append _ _).trans ih)
    _ _ _ _ h

/-- Two different extensions of `p` by one letter are not both prefixes of `q`. -/
theorem w7x_ne {p q : List ℕ} {a b : ℕ} (h1 : p ++ [a] <+: q) (h2 : p ++ [b] <+: q) : a = b := by
  obtain ⟨r1, h1⟩ := h1
  obtain ⟨r2, h2⟩ := h2
  have := h1.trans h2.symm
  simp only [List.append_assoc, List.singleton_append] at this
  exact (List.cons.inj (List.append_cancel_left this)).1

/-- If `s ++ [0] <+: q`, `p ++ [a] <+: s` and `p ++ [b] <+: q`, then `a = b`. -/
theorem w7x_ne' {p s q : List ℕ} {a b : ℕ} (hs : s ++ [0] <+: q) (h1 : p ++ [a] <+: s)
    (h2 : p ++ [b] <+: q) : a = b :=
  w7x_ne ((h1.trans (List.prefix_append _ _)).trans hs) h2

/-- An uncut occurrence is an occurrence. -/
theorem w7x_toSh {c : Note L → Bool} {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShOX c e p q σ) :
    ShO e p q σ :=
  @ShOX.rec L c (fun e p q σ _ => ShO e p q σ) (fun l p q σ _ => ShOG l p q σ)
    (fun l p q σ _ => ShOC l p q σ)
    (fun _ _ ih => ShO.note ih) (fun _ ih => ShO.conj ih) (fun _ ih => ShO.pinch ih)
    (fun _ ih => ShO.offd ih) (fun _ ih => ShO.seed ih) (fun _ ih => ShO.gens ih)
    ShOG.here (fun _ ih => ShOG.prin ih) (fun _ ih => ShOG.conns ih) (fun _ ih => ShOG.rest ih)
    (fun _ ih => ShOC.head ih) (fun _ ih => ShOC.rest ih)
    _ _ _ _ h

/-! ## 2. The hypotheses on the cut and the stop predicate -/

section Abs
variable (T : AT) (R : CEx L) (c : Note L → Bool) (G : ℕ) (Stop : List ℕ → Prop)

/-- The three facts about the cut used by the navigation. -/
structure W7xH : Prop where
  crowd : ∀ (q : List ℕ) (m : Note L) (ms : ℕ), Occ R [] true q m →
    QUY1Tree.sub T q = some (.leaf .crowd ms m.k (QPBXY.natSites m.sites)) → c m = true
  stop : ∀ (m : Note L) (p : List ℕ) (y : AT), m.grade < G → QUY1Tree.sub T p = some y →
    QPBXY.atKey y = some (QPBXY.noteKey m) → Stop p → c m = true
  split : ∀ (p : List ℕ) (y : AT) (bb : Bool), QUY1Tree.sub T p = some (.split bb y) → Stop p →
    Stop (p ++ [0])

variable {T R c G Stop}

/-- **The note chain over a principal**: it is never exposed below a stop at its tree vertex. The note
directly over the word has the key of the vertex, so the stop cuts it. -/
theorem w7x_chain (H : W7xH T R c G Stop) {e : CEx L} (hW : W7xWSa e) :
    ∀ {y : AT} {P q : List ℕ} {σ' : SInfo L}, TM y e → QUY1Tree.sub T P = some y → Stop P →
      y.mass < G → ShOX c e P q σ' → False := by
  induction hW with
  | tex => intro y P q σ' _ _ _ _ hx; cases hx
  | leaf => intro y P q σ' _ _ _ _ hx; cases hx
  | res => intro y P q σ' _ _ _ _ hx; cases hx
  | cw =>
    intro y P q σ' hT hs hst hm hx
    cases hx with
    | note hc _ =>
      cases hT with
      | note hni _ hk _ =>
        have := H.stop _ P y (hni.mass ▸ hm) hs (hk trivial) hst
        rw [hc] at this; exact absurd this (by simp)
  | note _ ih =>
    intro y P q σ' hT hs hst hm hx
    cases hx with
    | note _ h1 =>
      cases hT with
      | note _ hT' _ _ => exact ih hT' hs hst hm h1
  | conj _ ih =>
    intro y P q σ' hT hs hst hm hx
    cases hx with
    | conj h1 =>
      cases hT with
      | conj hT' => exact ih hT' hs hst hm h1

/-- **The key case**: an exposed shell strictly inside the principal of a shell whose principal vertex is a
stop of grade `< G` (the principal `offd (note m bd)` over a note chain). -/
theorem w7x_key (H : W7xH T R c G Stop) {pr : AT} {m : Note L} {bd : CEx L} {P q : List ℕ}
    {σ' : SInfo L} (hT : TM pr (.offd (.note m bd))) (hs : QUY1Tree.sub T P = some pr)
    (hws : W7xWSa (.note m bd)) (hst : Stop P) (hg : m.grade < G)
    (hoc : Occ R [] true P m) (h : ShOX c (.offd (.note m bd)) P q σ') : False := by
  cases h with
  | offd h1 =>
    cases hT with
    | offd hT1 =>
      rename_i y1
      have hs1 : QUY1Tree.sub T (P ++ [0]) = some y1 := QRL6V2CLink.sub_snoc hs rfl
      have hst1 := H.split P y1 false hs hst
      have hni : NI y1 m := by cases hT1 with | note hni _ _ _ => exact hni
      exact w7x_chain H hws hT1 hs1 hst1 (hni.mass ▸ hg) h1
    | crowd hx =>
      cases h1 with
      | note hc _ =>
        have := H.crowd P m _ hoc hs
        rw [hc] at this; exact absurd this (by simp)


end Abs

/-! ## 3. The navigation -/

/-- The conclusion at a shell occurrence at `q`: a `gcons` node of `T`, clock below `b`. -/
def W7xGood (T : AT) (b : ℕ) (q : List ℕ) (σ' : SInfo L) : Prop :=
  (∃ d iv x pr csT r, QUY1Tree.sub T q = some (.gcons d iv x pr csT r)) ∧ σ'.clock < b

/-- No shell occurrence `s` in `Sh` whose principal vertex `s ++ [0]` is a stop and whose grade is `< G` has
`s ++ [0] <+: q` (the occurrence at `q` is not inside that principal). -/
def W7xAnti (G : ℕ) (Stop : List ℕ → Prop) (Sh : List ℕ → SInfo L → Prop) (q : List ℕ) : Prop :=
  ∀ (s : List ℕ) (σs : SInfo L), Sh s σs → Stop (s ++ [0]) → σs.grade < G → ¬ (s ++ [0] <+: q)

/-- The occurrence context: occurrences of the subexpression are occurrences of the root. -/
def W7xCtx (R : CEx L) (e : CEx L) (p : List ℕ) : Prop :=
  ∀ (q' : List ℕ) (m' : Note L) (bb : Bool), Occ e p bb q' m' → Occ R [] bb q' m'

def W7xCtxG (R : CEx L) (l : List (CEx L)) (p : List ℕ) : Prop :=
  ∀ (q' : List ℕ) (m' : Note L) (bb : Bool), OccG l p bb q' m' → Occ R [] bb q' m'

def W7xCtxC (R : CEx L) (l : List (CEx L)) (p : List ℕ) : Prop :=
  ∀ (q' : List ℕ) (m' : Note L) (bb : Bool), OccC l p bb q' m' → Occ R [] bb q' m'

section Nav
variable {T : AT} {R : CEx L} {c : Note L → Bool} {G : ℕ} {Stop : List ℕ → Prop} {b : ℕ}

/-- **The navigation induction.** -/
theorem w7x_nav (H : W7xH T R c G Stop) {e : CEx L} {p q : List ℕ} {σ' : SInfo L}
    (h : ShOX c e p q σ') :
    ∀ (y : AT), TM y e → W7xCS b e → QUY1Tree.sub T p = some y → W7xCtx R e p →
      W7xGood T b q σ' ∧ W7xAnti G Stop (fun s σs => ShO e p s σs) q :=
  @ShOX.rec L c
    (fun e p q σ' _ => ∀ (y : AT), TM y e → W7xCS b e → QUY1Tree.sub T p = some y → W7xCtx R e p →
      W7xGood T b q σ' ∧ W7xAnti G Stop (fun s σs => ShO e p s σs) q)
    (fun l p q σ' _ => ∀ (y : AT), TMG y l → (∀ s ∈ l, W7xCSh b s) → QUY1Tree.sub T p = some y →
      W7xCtxG R l p → W7xGood T b q σ' ∧ W7xAnti G Stop (fun s σs => ShOG l p s σs) q)
    (fun l p q σ' _ => ∀ (y : AT), TMC y l → (∀ s ∈ l, W7xCS b s) → QUY1Tree.sub T p = some y →
      W7xCtxC R l p → W7xGood T b q σ' ∧ W7xAnti G Stop (fun s σs => ShOC l p s σs) q)
    -- note
    (fun _ _ ih y hT hC hs hx => by
      cases hT with
      | note _ hT' _ _ =>
        cases hC with
        | note hC' =>
          obtain ⟨a1, a2⟩ := ih y hT' hC' hs (fun q' m' bb ho => hx q' m' bb (.note ho))
          exact ⟨a1, fun s σs hsh hb => a2 s σs (by cases hsh with | note h => exact h) hb⟩)
    -- conj
    (fun _ ih y hT hC hs hx => by
      cases hT with
      | conj hT' =>
        cases hC with
        | conj hC' =>
          obtain ⟨a1, a2⟩ := ih y hT' hC' hs (fun q' m' bb ho => hx q' m' bb (.conj ho))
          exact ⟨a1, fun s σs hsh hb => a2 s σs (by cases hsh with | conj h => exact h) hb⟩)
    -- pinch
    (fun _ ih y hT hC hs hx => by
      cases hT with
      | pinch hT' =>
        cases hC with
        | pinch hC' =>
          obtain ⟨a1, a2⟩ := ih _ hT' hC' (QRL6V2CLink.sub_snoc hs rfl)
            (fun q' m' bb ho => hx q' m' bb (.pinch ho))
          exact ⟨a1, fun s σs hsh hb => a2 s σs (by cases hsh with | pinch h => exact h) hb⟩)
    -- offd
    (fun h' ih y hT hC hs hx => by
      cases hT with
      | offd hT' =>
        cases hC with
        | offd hC' =>
          obtain ⟨a1, a2⟩ := ih _ hT' hC' (QRL6V2CLink.sub_snoc hs rfl)
            (fun q' m' bb ho => hx q' m' bb (.offd ho))
          exact ⟨a1, fun s σs hsh hb => a2 s σs (by cases hsh with | offd h => exact h) hb⟩
      | crowd hext =>
        exfalso
        cases h' with
        | note hc _ =>
          have := H.crowd _ _ _ (hx _ _ true .crowd) hs
          rw [hc] at this; exact absurd this (by simp))
    -- seed
    (fun h' ih y hT hC hs hx => by
      cases hT with
      | word hs' hg =>
        cases hC with
        | word hc hcs =>
          obtain ⟨a1, a2⟩ := ih _ hs' hc (QRL6V2CLink.sub_snoc hs rfl)
            (fun q' m' bb ho => hx q' m' bb (.seed ho))
          refine ⟨a1, fun s σs hsh hb hb2 hpf => ?_⟩
          cases hsh with
          | seed h => exact a2 s σs h hb hb2 hpf
          | gens h =>
            have := w7x_ne' (a := 1) (b := 0) hpf (w7x_shOG_pf h) (w7x_prefix h')
            omega)
    -- gens
    (fun h' ih y hT hC hs hx => by
      cases hT with
      | word hs' hg =>
        cases hC with
        | word hc hcs =>
          obtain ⟨a1, a2⟩ := ih _ hg (fun s hs'' => by
              obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs''
              exact hcs k) (QRL6V2CLink.sub_snoc hs rfl)
            (fun q' m' bb ho => hx q' m' bb (.gens ho))
          refine ⟨a1, fun s σs hsh hb hb2 hpf => ?_⟩
          cases hsh with
          | seed h =>
            have := w7x_ne' (a := 0) (b := 1) hpf (QRL6V2CLink.shO_prefix h) (w7x_prefixG h')
            omega
          | gens h => exact a2 s σs h hb hb2 hpf)
    -- here
    (fun y hT hC hs hx => by
      cases hT with
      | cons hpr _ _ =>
        have hsh := hC _ (List.mem_cons_self ..)
        cases hsh with
        | shell _ hk _ _ _ =>
          refine ⟨⟨⟨_, _, _, _, _, _, hs⟩, hk⟩, fun s σs hsh hb hb2 hpf => ?_⟩
          have h1 := w7x_shOG_pf hsh
          have h2 := h1.length_le
          have h3 := hpf.length_le
          simp at h3
          omega)
    -- prin
    (fun h' ih y hT hC hs hx => by
      cases hT with
      | cons hpr hcs hr =>
        have hsh := hC _ (List.mem_cons_self ..)
        cases hsh with
        | shell hg hk hws hb hcs' =>
          obtain ⟨a1, a2⟩ := ih _ hpr (W7xCS.offd (W7xCS.note hb)) (QRL6V2CLink.sub_snoc hs rfl)
            (fun q' m' bb ho => hx q' m' bb (.prin ho))
          refine ⟨a1, fun s σs hsh2 hb1 hb2 hpf => ?_⟩
          cases hsh2 with
          | here =>
            exact w7x_key H hpr (QRL6V2CLink.sub_snoc hs rfl) hws hb1 (by rw [hg]; exact hb2)
              (hx _ _ true (.prin .crowd)) h'
          | prin h2 => exact a2 s σs h2 hb1 hb2 hpf
          | conns h2 =>
            have := w7x_ne' (a := 1) (b := 0) hpf (w7x_shOC_pf h2) (w7x_prefix h')
            omega
          | rest h2 =>
            have := w7x_ne' (a := 2) (b := 0) hpf (w7x_shOG_pf h2) (w7x_prefix h')
            omega)
    -- conns
    (fun h' ih y hT hC hs hx => by
      cases hT with
      | cons hpr hcs hr =>
        have hsh := hC _ (List.mem_cons_self ..)
        cases hsh with
        | shell hg hk hws hb hcs' =>
          obtain ⟨a1, a2⟩ := ih _ hcs (fun s hs'' => by
              obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hs''
              exact hcs' k) (QRL6V2CLink.sub_snoc hs rfl)
            (fun q' m' bb ho => hx q' m' bb (.conns ho))
          refine ⟨a1, fun s σs hsh2 hb1 hb2 hpf => ?_⟩
          cases hsh2 with
          | here =>
            have := w7x_ne hpf (w7x_prefixC h')
            omega
          | prin h2 =>
            have := w7x_ne' (a := 0) (b := 1) hpf (QRL6V2CLink.shO_prefix h2) (w7x_prefixC h')
            omega
          | conns h2 => exact a2 s σs h2 hb1 hb2 hpf
          | rest h2 =>
            have := w7x_ne' (a := 2) (b := 1) hpf (w7x_shOG_pf h2) (w7x_prefixC h')
            omega)
    -- rest (colleagues)
    (fun h' ih y hT hC hs hx => by
      cases hT with
      | cons hpr hcs hr =>
        obtain ⟨a1, a2⟩ := ih _ hr (fun s hs'' => hC s (List.mem_cons_of_mem _ hs''))
          (QRL6V2CLink.sub_snoc hs rfl) (fun q' m' bb ho => hx q' m' bb (.rest ho))
        refine ⟨a1, fun s σs hsh2 hb1 hb2 hpf => ?_⟩
        cases hsh2 with
        | here =>
          have := w7x_ne hpf (w7x_prefixG h')
          omega
        | prin h2 =>
          have := w7x_ne' (a := 0) (b := 2) hpf (QRL6V2CLink.shO_prefix h2) (w7x_prefixG h')
          omega
        | conns h2 =>
          have := w7x_ne' (a := 1) (b := 2) hpf (w7x_shOC_pf h2) (w7x_prefixG h')
          omega
        | rest h2 => exact a2 s σs h2 hb1 hb2 hpf)
    -- head
    (fun h' ih y hT hC hs hx => by
      cases hT with
      | cons hy hr =>
        obtain ⟨a1, a2⟩ := ih _ hy (hC _ (List.mem_cons_self ..)) (QRL6V2CLink.sub_snoc hs rfl)
          (fun q' m' bb ho => hx q' m' bb (.head ho))
        refine ⟨a1, fun s σs hsh2 hb1 hb2 hpf => ?_⟩
        cases hsh2 with
        | head h2 => exact a2 s σs h2 hb1 hb2 hpf
        | rest h2 =>
          have := w7x_ne' (a := 1) (b := 0) hpf (w7x_shOC_pf h2) (w7x_prefix h')
          omega)
    -- rest (connectors)
    (fun h' ih y hT hC hs hx => by
      cases hT with
      | cons hy hr =>
        obtain ⟨a1, a2⟩ := ih _ hr (fun s hs'' => hC s (List.mem_cons_of_mem _ hs''))
          (QRL6V2CLink.sub_snoc hs rfl) (fun q' m' bb ho => hx q' m' bb (.rest ho))
        refine ⟨a1, fun s σs hsh2 hb1 hb2 hpf => ?_⟩
        cases hsh2 with
        | head h2 =>
          have := w7x_ne' (a := 0) (b := 1) hpf (QRL6V2CLink.shO_prefix h2) (w7x_prefixC h')
          omega
        | rest h2 => exact a2 s σs h2 hb1 hb2 hpf)
    _ _ _ _ h

end Nav

/-! ## 4. At the root of a capped shell -/

section Root
variable {F : RuleFam} {γ θ : ℝ} {C θ0 β' : ℝ} {K : Count.Consts}

/-- **Navigation at the root**: an uncut occurrence of the root expression sits at a `gcons` node of the
actual tree with clock below `j`, and no stop-principal shell of grade below the root's has the occurrence in
its principal. Needs `SpineStmt` (a crowd note at a crowd leaf is cut). -/
theorem w7x_root (h : FC.LegalRunHyp (F.P γ) F.par (F.n γ) C θ0 β' K) (hS : SpineStmt F γ)
    {L : ℕ} {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx}
    {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t) {q : List ℕ} {σ' : SInfo L}
    (hsh : ShOX (cutYO F γ θ L ω j i t) (rootE F γ L ω j i) [] q σ') :
    W7xGood (QPBXY.rootT F γ L ω j i) j q σ' ∧
      W7xAnti (grade F γ ω L j i) (QPBXY.StopAt F γ θ L ω j i)
        (fun s σs => ShO (rootE F γ L ω j i) [] s σs) q := by
  refine w7x_nav (T := QPBXY.rootT F γ L ω j i) (R := rootE F γ L ω j i)
    (G := grade F γ ω L j i) (Stop := QPBXY.StopAt F γ θ L ω j i) ?_ hsh _
    ((linv_canon h hf.1 L j).1.ord i) (w7x_cs_rootE F γ L ω j i).1 rfl (fun _ _ _ ho => ho)
  exact
    { crowd := fun q m ms ho hq =>
        decide_eq_true (Or.inr ⟨hS L ω j i t hf q m ms ho hq, q, ms, ho, hq⟩)
      stop := fun m p y hg hy hk hs => w7_cut_of_stop t hg hy hk hs
      split := fun p y bb hs hst => w7_stopClass_split hs hst }

end Root

/-! ## 5. The leaves at `F3g` -/

section F3gLeaves
variable {Crec : QRPC.ConstRec} [QRPC.Adm Crec] (P : DisorderLaw)

/-- A prefix of `q' ++ [0]` of the form `q ++ [0]` with `q ≠ q'` is a prefix of `q'`. -/
theorem w7x_pf_snoc {q q' : List ℕ} (hne : q ≠ q') (h : q ++ [0] <+: q' ++ [0]) : q ++ [0] <+: q' := by
  obtain ⟨r, hr⟩ := h
  rcases List.eq_nil_or_concat r with rfl | ⟨r', z, rfl⟩
  · exact absurd (List.append_cancel_right (by simpa using hr : q ++ [0] = q' ++ [0])) hne
  · refine ⟨r', ?_⟩
    have : q ++ [0] ++ r' ++ [z] = q' ++ [0] := by simpa [List.append_assoc] using hr
    have h2 := List.append_inj' this (by simp)
    exact h2.1

/-- **The grade of a nonroot tag with clock below `j` is below the root's.** -/
theorem w7x_grade_lt {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St (F3g Crec P QUConst.qStar) γ ω L j).ord.idx}
    {t : ShellIx (St (F3g Crec P QUConst.qStar) γ ω L j).aIdx}
    (hf : CapFail (F3g Crec P QUConst.qStar) γ L ω j i t) {τ : CLEx L}
    (hτ : τ ∈ ltYCx (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      L ω j i t)
    {e : List ℕ × SInfo L × KRow} (he : e ∈ tagPF (F3g Crec P QUConst.qStar) γ ω τ)
    (hr : rootInfo τ ≠ some e.2.1) (hcl : e.2.1.clock < j) :
    e.2.1.grade < grade (F3g Crec P QUConst.qStar) γ ω L j i := by
  have hleg := QXFinal.legal_X P.densityBound hγ
  have hmap : (tagPF (F3g Crec P QUConst.qStar) γ ω τ).map Prod.snd =
      tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := QRL6F.pfTagP_map_snd _ _ τ []
  have hx : e.2 ∈ tagF (F := F3g Crec P QUConst.qStar) (γ := γ) ω τ := by
    rw [← hmap]; exact List.mem_map_of_mem he
  have hP : ((F3g Crec P QUConst.qStar).Pr γ ω).Valid :=
    SH.withRq_valid (F3g Crec P QUConst.qStar).bp hleg.valid
  have hC := QPBXBitsInv.F3_Cphg (Crec := Crec) (P := P) (q := QUConst.qStar) γ ω
  obtain ⟨-, h2, -⟩ := QRL6A.sow_of_tag hleg hf.1 hP hC hτ hx hr
  have h3 := PX.ST.sel_grade_ge ((F3g Crec P QUConst.qStar).Pr γ ω)
    (St (F3g Crec P QUConst.qStar) γ ω L j) i hf.2.2.1
  have hk : (St (F3g Crec P QUConst.qStar) γ ω L j).k = 1 + j := runStW_clock _ _ _ _ _ _ j
  rw [hk] at h3
  have hmono : ((F3g Crec P QUConst.qStar).Pr γ ω).a (e.2.1.clock + 2) ≤
      ((F3g Crec P QUConst.qStar).Pr γ ω).a (1 + j) := by
    show QPConstEx.aT (e.2.1.clock + 2) ≤ QPConstEx.aT (1 + j)
    exact QPConstEx.aT_strictMono.monotone (by omega)
  show _ < ((St (F3g Crec P QUConst.qStar) γ ω L j).ord.entry i).grade
  have h2' : e.2.1.grade < ((F3g Crec P QUConst.qStar).Pr γ ω).a (e.2.1.clock + 2) := h2
  omega

/-- **`W7NoInside` at `F3g`** from `SpineStmt`: an uncut occurrence is a `gcons` node of the actual tree,
so it is not strictly inside a leaf. -/
theorem w7x_noInside {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hS : SpineStmt (F3g Crec P QUConst.qStar) γ) :
    W7NoInside (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3) := by
  intro L ω j i t hf τ hτ hne e q hE
  rintro ⟨p', k, ms, c, iv, hp, hlt, hleaf⟩
  have hleg := QXFinal.legal_X P.densityBound hγ
  obtain ⟨he, hr, -, hq⟩ := hE
  obtain ⟨q'', hq'', hshX⟩ := w7x_tagPF hτ he hr
  have h1 : q'' = q := List.append_cancel_left (hq''.symm.trans hq)
  subst h1
  obtain ⟨⟨d, iv', x, pr, csT, r, hsub⟩, -⟩ := (w7x_root hleg hS hf hshX).1
  obtain ⟨r0, rfl⟩ := hp
  rcases r0 with _ | ⟨a, r0⟩
  · simp at hlt
  · rw [w7g_sub_leaf hleaf] at hsub
    cases hsub

/-- **`W7AntiStmt` at `F3g`** from `SpineStmt` and `W7OwnStop`. -/
theorem w7x_anti {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ)
    (hS : SpineStmt (F3g Crec P QUConst.qStar) γ)
    (hO : W7OwnStop (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3)) :
    W7AntiStmt (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3) := by
  intro L ω j i t hf τ hτ hne e e' q q' hE hE' hqq hpre
  have hleg := QXFinal.legal_X P.densityBound hγ
  have hstop := hO L ω j i t hf τ hτ hne e q hE
  obtain ⟨he, hr, -, hq⟩ := hE
  obtain ⟨he', hr', -, hq'⟩ := hE'
  obtain ⟨q1, hq1, hsh1⟩ := w7x_tagPF hτ he hr
  obtain ⟨q2, hq2, hsh2⟩ := w7x_tagPF hτ he' hr'
  have e1 : q1 = q := List.append_cancel_left (hq1.symm.trans hq)
  have e2 : q2 = q' := List.append_cancel_left (hq2.symm.trans hq')
  subst e1 e2
  obtain ⟨⟨-, hcl⟩, -⟩ := w7x_root hleg hS hf hsh1
  have hg := w7x_grade_lt P hγ hf hτ he hr hcl
  exact (w7x_root hleg hS hf hsh2).2 _ e.2.1 (w7x_toSh hsh1) hstop hg (w7x_pf_snoc hqq hpre)

/-- **`BudZspanR` at `F3g`**: only `W7OwnStop` (and `SpineStmt`) is left. -/
theorem budZspanR_F3gX {γ : ℝ} (hγ : (F3g Crec P QUConst.qStar).InRange γ) (KA p' : ℝ)
    (ps : ZsO (F3g Crec P QUConst.qStar) γ)
    (hS : SpineStmt (F3g Crec P QUConst.qStar) γ)
    (hO : W7OwnStop (F3g Crec P QUConst.qStar) γ
      (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3)) (2 / 3)) :
    BudZspanR (F3g Crec P QUConst.qStar) γ (QPBXTCLink.cutYO (F3g Crec P QUConst.qStar) γ (2 / 3))
      (QPBXY.kTg Crec)
      (clsW (F3g Crec P QUConst.qStar) γ (prPaper KA p') (QRL6V2.zsQ₀ Crec P γ) ps) :=
  budZspanR_F3gK P hγ KA p' ps hO (w7x_noInside P hγ hS) (w7x_anti P hγ hS hO)

end F3gLeaves

end QRM7
