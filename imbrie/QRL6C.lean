import imbrie.QRL6
import imbrie.QPRun
import imbrie.QPBXMEx
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXTermsTag
import imbrie.QPBXTermsC
import imbrie.QPBXTermsCRun
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCLinkF3
import imbrie.QPClsWin

/-! # QRL6C · L6c (`AntiChain2R`), first layer: the positions of a term's rows are shell occurrences

Round of 2026-12-09, item M9 L6, piece L6c. Log: `QR_L6_log.md`. New file; no existing file edited.

**Proved.**
* `ShE e p q σ`: shell occurrences of a `CEx` at the `CLEx`/`tagP` position conventions (a shell is its own
  occurrence; principal `0`; connector `k` at `1 :: 1^k ++ [0]`; colleague `k` of a word at `1 :: 2^k`).
* `shE_of_tagP`: every positioned row of a labeling of `e` (any plan) is a shell occurrence of `e`.
* `shE_shift`: occurrences are translation invariant.
* **`tagPF_root_or_occ`** (TREE-LINK, term side): a positioned row of a term of `ltYCx` is the root's own
  row at `[]` (tag = `rootInfo τ`), or sits at `[0, 0] ++ q` with `ShE (rootE …) [] q σ`.

**Open (L6c, see the log):** `ShE → ShO` on `rootE` (needs `TM`: every colleague of a word of `rootE` is a
shell); positions `q` of `ShO` are `gcons` positions of `rootT` (`TM`, `QPBXTCLink.root_facts`); the projected
geometry (non-stopped ⇒ positive projected length, incomparable ⇒ disjoint projected interiors, node cell sets
are cell intervals). -/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPBXM QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop

namespace QRL6C

open QPBXTCLink QRL6 QPClsWin

variable {L : ℕ}

/-- **Shell occurrences of a `CEx` at `tagP`'s position conventions.** -/
inductive ShE : CEx L → List ℕ → List ℕ → SInfo L → Prop
  | shell {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {p : List ℕ} :
      ShE (.shell σ c κ0 prin n nums cs) p p σ
  | prin {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {p q : List ℕ} {σ' : SInfo L} :
      ShE prin (p ++ [0]) q σ' → ShE (.shell σ c κ0 prin n nums cs) p q σ'
  | conn {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {prin : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} {p q : List ℕ} {σ' : SInfo L} (k : Fin n) :
      ShE (cs k) (p ++ 1 :: (List.replicate k.val 1 ++ [0])) q σ' →
        ShE (.shell σ c κ0 prin n nums cs) p q σ'
  | note {m : Note L} {e : CEx L} {p q : List ℕ} {σ : SInfo L} : ShE e p q σ → ShE (.note m e) p q σ
  | conj {T : Op L} {e : CEx L} {p q : List ℕ} {σ : SInfo L} : ShE e p q σ → ShE (.conj T e) p q σ
  | pinch {e : CEx L} {p q : List ℕ} {σ : SInfo L} : ShE e (p ++ [0]) q σ → ShE (.pinch e) p q σ
  | offd {e : CEx L} {p q : List ℕ} {σ : SInfo L} : ShE e (p ++ [0]) q σ → ShE (.offd e) p q σ
  | seed {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {p q : List ℕ} {σ : SInfo L} :
      ShE s (p ++ [0]) q σ → ShE (.word c s n sh) p q σ
  | gen {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} {p q : List ℕ} {σ : SInfo L} (k : Fin n) :
      ShE (sh k) (p ++ 1 :: List.replicate k.val 2) q σ → ShE (.word c s n sh) p q σ

/-- **Occurrences are translation invariant** (the placement is a common prefix). -/
theorem shE_shift {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShE e p q σ) :
    ∀ r p' : List ℕ, p = r ++ p' → ∃ q', q = r ++ q' ∧ ShE e p' q' σ := by
  induction h with
  | shell => intro r p' hp; exact ⟨p', hp, .shell⟩
  | prin _ ih =>
      intro r p' hp
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [0]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, .prin h2⟩
  | conn k _ ih =>
      intro r p' hp
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ 1 :: (List.replicate k.val 1 ++ [0])) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, .conn k h2⟩
  | note _ ih => intro r p' hp; obtain ⟨q', h1, h2⟩ := ih r p' hp; exact ⟨q', h1, .note h2⟩
  | conj _ ih => intro r p' hp; obtain ⟨q', h1, h2⟩ := ih r p' hp; exact ⟨q', h1, .conj h2⟩
  | pinch _ ih =>
      intro r p' hp
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [0]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, .pinch h2⟩
  | offd _ ih =>
      intro r p' hp
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [0]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, .offd h2⟩
  | seed _ ih =>
      intro r p' hp
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ [0]) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, .seed h2⟩
  | gen k _ ih =>
      intro r p' hp
      obtain ⟨q', h1, h2⟩ := ih r (p' ++ 1 :: List.replicate k.val 2) (by rw [hp, List.append_assoc])
      exact ⟨q', h1, .gen k h2⟩

/-- Membership in a flattened `ofFn`. -/
theorem mem_flatten_ofFn {α : Type} {n : ℕ} {f : Fin n → List α} {x : α}
    (h : x ∈ (List.ofFn f).flatten) : ∃ k, x ∈ f k := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
  exact ⟨k, hx⟩

/-- A unary labeled item over the labelings of a child. -/
theorem tagP_un_item {plusAt : ℕ → Config L} {val : KRow → ℝ} {k : UKind L} {S : Finset (Fin L)}
    {l : List (CLEx L)} {τ : CLEx L} (hk : ∀ σ c κ n cs, k ≠ .shell σ c κ n cs)
    (h : τ ∈ (pairs S).flatMap fun w => l.map fun a => CLEx.un k S w.1 w.2 a) {p : List ℕ}
    {x : List ℕ × SInfo L × KRow} (hx : x ∈ tagP plusAt val τ p) :
    ∃ a ∈ l, x ∈ tagP plusAt val a (p ++ ukOff k) := by
  obtain ⟨w, -, a, ha, rfl⟩ := QPBXLabInj.mem_unItems h
  refine ⟨a, ha, ?_⟩
  cases k with
  | shell σ c κ n cs => exact absurd rfl (hk σ c κ n cs)
  | pinch => simpa [tagP] using hx
  | offd => simpa [tagP] using hx
  | conj T => simpa [tagP] using hx
  | note m => simpa [tagP] using hx

/-- **The positioned rows of a labeling are shell occurrences of the labeled expression.** -/
theorem shE_of_tagP (pl : PlanC L) (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ (e : CEx L) (τ : CLEx L), τ ∈ labelingsC pl e → ∀ (p : List ℕ) (x : List ℕ × SInfo L × KRow),
      x ∈ tagP plusAt val τ p → ShE e p x.1 x.2.1
  | .tex _, τ, hτ, p, x, hx => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; simp [tagP] at hx
  | .leaf _ _, τ, hτ, p, x, hx => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; simp [tagP] at hx
  | .res _ _ _ _ _, τ, hτ, p, x, hx => by
      simp only [labelingsC, List.mem_singleton] at hτ; subst hτ; simp [tagP] at hx
  | .pinch e, τ, hτ, p, x, hx => by
      obtain ⟨a, ha, hxa⟩ := tagP_un_item (by intro _ _ _ _ _ h; cases h) hτ hx
      exact .pinch (shE_of_tagP pl plusAt val e a ha _ x hxa)
  | .offd e, τ, hτ, p, x, hx => by
      obtain ⟨a, ha, hxa⟩ := tagP_un_item (by intro _ _ _ _ _ h; cases h) hτ hx
      exact .offd (shE_of_tagP pl plusAt val e a ha _ x hxa)
  | .conj T e, τ, hτ, p, x, hx => by
      obtain ⟨a, ha, hxa⟩ := tagP_un_item (by intro _ _ _ _ _ h; cases h) hτ hx
      have := shE_of_tagP pl plusAt val e a ha _ x hxa
      simp only [ukOff, List.append_nil] at this
      exact .conj this
  | .note m e, τ, hτ, p, x, hx => by
      unfold labelingsC at hτ
      split_ifs at hτ with hc
      · simp only [List.mem_singleton] at hτ; subst hτ; simp [tagP] at hx
      · obtain ⟨a, ha, hxa⟩ := tagP_un_item (by intro _ _ _ _ _ h; cases h) hτ hx
        have := shE_of_tagP pl plusAt val e a ha _ x hxa
        simp only [ukOff, List.append_nil] at this
        exact .note this
  | .word c s m sh, τ, hτ, p, x, hx => by
      obtain ⟨w0, a0, z, z', as, -, ha0, -, has, rfl⟩ := QPBXLabInj.mem_labelingsC_word hτ
      simp only [tagP, List.mem_append] at hx
      rcases hx with hx | hx
      · exact .seed (shE_of_tagP pl plusAt val s a0 ha0 _ x hx)
      · obtain ⟨k, hk⟩ := mem_flatten_ofFn hx
        exact .gen k (shE_of_tagP pl plusAt val (sh k) (as k) (has k) _ x hk)
  | .shell σ c κ0 pr n nums cs, τ, hτ, p, x, hx => by
      obtain ⟨w0, a0, z, z', as, -, ha0, -, has, rfl⟩ := QPBXLabInj.mem_labelingsC_shell hτ
      simp only [tagP, List.mem_append, List.mem_map] at hx
      rcases hx with (hx | ⟨h, -, rfl⟩) | hx
      · exact .prin (shE_of_tagP pl plusAt val pr a0 ha0 _ x hx)
      · exact .shell
      · obtain ⟨k, hk⟩ := mem_flatten_ofFn hx
        exact .conn k (shE_of_tagP pl plusAt val (cs k) (as k) (has k) _ x hk)

/-- An opaque old subtree has no shell occurrence. -/
theorem not_shE_tex {e : TEx L} {p q : List ℕ} {σ : SInfo L} : ¬ ShE (.tex e) p q σ := by
  intro h; cases h

/-- **TREE-LINK, term side.** A positioned row of a term of `ltYCx` is the root's own row (position `[]`, tag
`rootInfo τ`) or a shell occurrence of the root expression `rootE` placed at `[0, 0]`. -/
theorem tagPF_root_or_occ {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) {x : List ℕ × SInfo L × KRow} (hx : x ∈ tagPF F γ ω τ) :
    (x.1 = [] ∧ rootInfo τ = some x.2.1) ∨
      ∃ q, x.1 = [0, 0] ++ q ∧ ShE (rootE F γ L ω j i) [] q x.2.1 := by
  have hroot := rootInfo_ltYCx hτ
  have h := shE_of_tagP _ _ _ _ τ hτ [] x hx
  obtain ⟨q0, σ, r⟩ := x
  change ShE (QPBXTC.rootC (F.Pr γ ω) j (texCAt F γ ω L j) (texAt F γ ω L j) 1 i t) [] q0 σ at h
  unfold QPBXTC.rootC at h
  cases h with
  | shell => exact Or.inl ⟨rfl, hroot⟩
  | prin h' =>
      cases h' with
      | offd h'' =>
          obtain ⟨q', h1, h2⟩ := shE_shift h'' [0, 0] [] (by simp)
          exact Or.inr ⟨q', h1, h2⟩
  | conn k h' => exact absurd h' not_shE_tex

/-! ## From `ShE` to the oracle's `ShO` -/

mutual
/-- **Shells only as colleagues** (the shape of the run's expressions, `QPBXTermsCRun`: `tshExC` builds the
colleagues of words, and nothing else is a shell): `CS e` for a non-shell expression, `CSh e` for a shell. -/
inductive CS : CEx L → Prop
  | tex {e : TEx L} : CS (.tex e)
  | leaf {k : LeafKind} {X : Op L} : CS (.leaf k X)
  | res {lg : Bool} {e : CEx L} {n : ℕ} {sh : Fin n → CEx L} {D : Op L} : CS (.res lg e n sh D)
  | pinch {e : CEx L} : CS e → CS (.pinch e)
  | offd {e : CEx L} : CS e → CS (.offd e)
  | conj {T : Op L} {e : CEx L} : CS e → CS (.conj T e)
  | note {m : Note L} {e : CEx L} : CS e → CS (.note m e)
  | word {c : ℝ} {s : CEx L} {n : ℕ} {sh : Fin n → CEx L} : CS s → (∀ k, CSh (sh k)) → CS (.word c s n sh)
/-- A shell whose principal and connectors have shells only as colleagues. -/
inductive CSh : CEx L → Prop
  | shell {σ : SInfo L} {c : ℝ} {κ0 : Config L → Config L → ℝ} {pr : CEx L} {n : ℕ}
      {nums : Fin n → NumD L} {cs : Fin n → CEx L} :
      CS pr → (∀ k, CS (cs k)) → CSh (.shell σ c κ0 pr n nums cs)
end

/-- A connector chain: an occurrence in the `k`-th connector is an occurrence of the chain. -/
theorem shOC_ofFn {q : List ℕ} {σ : SInfo L} : ∀ {n : ℕ} (f : Fin n → CEx L) (k : Fin n) (p : List ℕ),
    ShO (f k) (p ++ (List.replicate k.val 1 ++ [0])) q σ → ShOC (List.ofFn f) p q σ
  | 0, _, k, _, _ => k.elim0
  | n + 1, f, k, p, h => by
      rw [List.ofFn_succ]
      refine Fin.cases (motive := fun k => ShO (f k) (p ++ (List.replicate k.val 1 ++ [0])) q σ →
        ShOC (f 0 :: List.ofFn fun i : Fin n => f i.succ) p q σ) ?_ ?_ k h
      · intro h0; exact .head (by simpa using h0)
      · intro i hi
        refine .rest (shOC_ofFn (fun i : Fin n => f i.succ) i (p ++ [1]) ?_)
        simpa [List.replicate_succ, List.append_assoc] using hi

/-- A colleague chain: an occurrence in the `k`-th colleague is an occurrence of the chain. -/
theorem shOG_ofFn {q : List ℕ} {σ : SInfo L} : ∀ {n : ℕ} (f : Fin n → CEx L) (k : Fin n) (p : List ℕ),
    (∀ rest, ShOG (f k :: rest) (p ++ List.replicate k.val 2) q σ) → ShOG (List.ofFn f) p q σ
  | 0, _, k, _, _ => k.elim0
  | n + 1, f, k, p, h => by
      rw [List.ofFn_succ]
      refine Fin.cases (motive := fun k => (∀ rest, ShOG (f k :: rest) (p ++ List.replicate k.val 2) q σ) →
        ShOG (f 0 :: List.ofFn fun i : Fin n => f i.succ) p q σ) ?_ ?_ k h
      · intro h0; simpa using h0 (List.ofFn fun i : Fin n => f i.succ)
      · intro i hi
        refine .rest (shOG_ofFn (fun i : Fin n => f i.succ) i (p ++ [2]) fun rest => ?_)
        simpa [List.replicate_succ, List.append_assoc] using hi rest

/-- **`ShE` gives the oracle's `ShO`** on an expression whose shells are colleagues only. -/
theorem shO_of_shE {e : CEx L} {p q : List ℕ} {σ : SInfo L} (h : ShE e p q σ) :
    (CS e → ShO e p q σ) ∧ (CSh e → ∀ rest, ShOG (e :: rest) p q σ) := by
  induction h with
  | shell =>
      refine ⟨fun hc => ?_, fun _ _ => ShOG.here⟩
      cases hc
  | prin _ ih =>
      refine ⟨fun hc => ?_, fun hc rest => ?_⟩
      · cases hc
      · cases hc with
        | shell hp _ => exact ShOG.prin (ih.1 hp)
  | conn k _ ih =>
      refine ⟨fun hc => ?_, fun hc rest => ?_⟩
      · cases hc
      · cases hc with
        | shell _ hcs =>
            refine ShOG.conns (shOC_ofFn _ k _ ?_)
            simpa [List.append_assoc] using ih.1 (hcs k)
  | note _ ih =>
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · cases hc with
        | note h => exact ShO.note (ih.1 h)
      · cases hc
  | conj _ ih =>
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · cases hc with
        | conj h => exact ShO.conj (ih.1 h)
      · cases hc
  | pinch _ ih =>
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · cases hc with
        | pinch h => exact ShO.pinch (ih.1 h)
      · cases hc
  | offd _ ih =>
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · cases hc with
        | offd h => exact ShO.offd (ih.1 h)
      · cases hc
  | seed _ ih =>
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · cases hc with
        | word hs _ => exact ShO.seed (ih.1 hs)
      · cases hc
  | gen k _ ih =>
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · cases hc with
        | word _ hsh =>
            refine ShO.gens (shOG_ofFn _ k _ fun rest => ?_)
            simpa [List.append_assoc] using ih.2 (hsh k) rest
      · cases hc

/-- **The colleague-shape of the root expressions** (open run invariant, the same induction along `texCW`
as L6d): `CS` holds for the root expression of every principal at every step. -/
def RootShapeStmt (F : RuleFam) (γ : ℝ) : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx), CS (rootE F γ L ω j i)

/-- **TREE-LINK, oracle side**: given the colleague shape, every non-root positioned row of a term of `ltYCx`
sits at `[0, 0] ++ q` with `q` a shell occurrence `ShO` of `rootE` (the occurrences `zsStop` reads). -/
theorem tagPF_shO {F : RuleFam} {γ : ℝ} {cut : CutFam F γ} (hS : RootShapeStmt F γ) {L : ℕ} {ω : Disorder}
    {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) {x : List ℕ × SInfo L × KRow} (hx : x ∈ tagPF F γ ω τ)
    (hr : rootInfo τ ≠ some x.2.1) :
    ∃ q, x.1 = [0, 0] ++ q ∧ ShO (rootE F γ L ω j i) [] q x.2.1 := by
  rcases tagPF_root_or_occ hτ hx with ⟨-, h⟩ | ⟨q, h1, h2⟩
  · exact absurd h hr
  · exact ⟨q, h1, (shO_of_shE h2).1 (hS L ω j i)⟩

/-- **Non-stop entries**: a non-root, non-`zsStop` positioned row sits at `[0,0] ++ q` with no `StopAt`
position below-or-at `q ++ [0]`, i.e. neither the node's vertex nor its principal is at or below a stop. -/
theorem nonStop_entry {F : RuleFam} {γ θ : ℝ} {cut : CutFam F γ} (hS : RootShapeStmt F γ) {L : ℕ}
    {ω : Disorder} {j : ℕ} {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} {τ : CLEx L}
    (hτ : τ ∈ ltYCx F γ cut L ω j i t) {x : List ℕ × SInfo L × KRow} (hx : x ∈ tagPF F γ ω τ)
    (hr : rootInfo τ ≠ some x.2.1) (hz : ¬ zsStop F γ θ L ω j i t τ x.2.1) :
    ∃ q, x.1 = [0, 0] ++ q ∧ ShO (rootE F γ L ω j i) [] q x.2.1 ∧
      ∀ p, QPBXY.StopAt F γ θ L ω j i p → ¬ p <+: q ++ [0] := by
  obtain ⟨q, h1, h2⟩ := tagPF_shO hS hτ hx hr
  exact ⟨q, h1, h2, fun p hp hpq => hz ⟨q, p, h2, hp, hpq⟩⟩

end QRL6C
