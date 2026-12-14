import imbrie.QPClsWin
import imbrie.QPRun
import imbrie.QPT2CatCode
import imbrie.QPT2Cover
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXTermsC
import imbrie.QPBXTCStopRule
import imbrie.QPBXTCCert
import imbrie.QPClsWinChk

/-! # QRM7W8 · M7 W8: `ActWinR` reduced to one per-node window condition; the node's activity

Round of 2026-12-09 (second M7 round). Log: `QR_M7_log.md` §9. New file.

**What `ActWinR` says.** At a surviving term, all copies of one node occurrence have the same active set. A node
occurrence is `.un (.shell σ …) S z z' a` in the shadow `toL τ`; its rows are `rowAt σ plusAt z z' I`, one per
window `I ∈ σ.wins` (`krows`), repeated or dropped by `mtrans`. So all copies share the label pair `(z, z′)`, and
`x ∈ act (rowAt … I) ↔ x ∈ I ∧ DiffZ z z' x` with `DiffZ` independent of `I` (`mem_act_rowAt`). Hence
(`actWinR_of_inWins`) `ActWinR` follows from `WinsCover` at every node occurrence: an active site of one window lies
in every window of the node. This is also necessary in the only interesting direction
(`QPClsWin.act_rowAt_sub`).

**The node's activity (stated).** Under `WinsCover` every copy's active set is `nodeAct σ z z'`, the active sites of
the pair in the union of the node's windows (`act_eq_nodeAct`). That is the shared `act`.

**Content (frozen, `ActInWinsR`).** `WinsCover` at every node occurrence of every surviving term. Paper route
(`QR_M7_log.md` §9): every window `winS (l, r)` contains the principal booking (`l, r ≥ 0`), and a nonzero
compression of the principal's labeled monomial on `σ.S` forces `z = z'` off the principal booking (the monomial
acts as the identity there). The second half is a support invariant of labeled monomials, not yet in Lean.
-/

set_option autoImplicit false

noncomputable section
open scoped Classical
open MBL ImbrieModel PX PX.PW PX.RS PX.RP QPRun QPT2Cat QPT2Cover QPBXT
  QPBXTC QPBXTCStop

namespace QRM7

open PX.FH QPBXTC.CLEx QPBXTCCert QPClsWin

section Pure
variable {L : ℕ}

/-- **The active-site predicate of a label pair** (independent of the window): exactly one of `z`, `z′`
differs from `plus` at the site `x`. -/
def DiffZ (p z z' : Config L) (x : ℤ) : Prop :=
  ((∃ s : Fin L, z s ≠ p s ∧ ((s : ℕ) : ℤ) = x) ∧ ¬ ∃ s : Fin L, z' s ≠ p s ∧ ((s : ℕ) : ℤ) = x) ∨
    ((∃ s : Fin L, z' s ≠ p s ∧ ((s : ℕ) : ℤ) = x) ∧ ¬ ∃ s : Fin L, z s ≠ p s ∧ ((s : ℕ) : ℤ) = x)

/-- **The active set of a row is the pair's active sites inside the row's window.** -/
theorem mem_act_rowAt (σ : SInfo L) (plusAt : ℕ → Config L) (z z' : Config L) (I : PP.Iv) (x : ℤ) :
    x ∈ act (rowAt σ plusAt z z' I) ↔ DiffZ (plusAt σ.clock) z z' x ∧ I.lo ≤ x ∧ x ≤ I.hi := by
  rw [mem_act]
  show (x ∈ dset z (plusAt σ.clock) I \ dset z' (plusAt σ.clock) I ∪
        dset z' (plusAt σ.clock) I \ dset z (plusAt σ.clock) I) ∧ I.lo ≤ x ∧ x ≤ I.hi ↔ _
  rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff, QPBXR1.mem_dset, QPBXR1.mem_dset]
  unfold DiffZ
  constructor
  · rintro ⟨h, h1, h2⟩
    refine ⟨?_, h1, h2⟩
    rcases h with ⟨⟨hs, -⟩, hn⟩ | ⟨⟨hs, -⟩, hn⟩
    · exact Or.inl ⟨hs, fun hc => hn ⟨hc, h1, h2⟩⟩
    · exact Or.inr ⟨hs, fun hc => hn ⟨hc, h1, h2⟩⟩
  · rintro ⟨h, h1, h2⟩
    refine ⟨?_, h1, h2⟩
    rcases h with ⟨hs, hn⟩ | ⟨hs, hn⟩
    · exact Or.inl ⟨⟨hs, h1, h2⟩, fun hc => hn hc.1⟩
    · exact Or.inr ⟨⟨hs, h1, h2⟩, fun hc => hn hc.1⟩

/-- **WIN-COVER at one node occurrence**: an active site of the pair in one window of the node lies in every
window of the node. -/
def WinsCover (σ : SInfo L) (plusAt : ℕ → Config L) (z z' : Config L) : Prop :=
  ∀ I ∈ σ.wins, ∀ I' ∈ σ.wins, ∀ x, x ∈ act (rowAt σ plusAt z z' I) → I'.lo ≤ x ∧ x ≤ I'.hi

/-- Under `WinsCover`, two windows of the node give the same active set. -/
theorem act_eq_of_cover {σ : SInfo L} {plusAt : ℕ → Config L} {z z' : Config L}
    (hc : WinsCover σ plusAt z z') {I I' : PP.Iv} (hI : I ∈ σ.wins) (hI' : I' ∈ σ.wins) :
    act (rowAt σ plusAt z z' I) = act (rowAt σ plusAt z z' I') := by
  ext x
  constructor
  · intro hx
    have h1 := hc I hI I' hI' x hx
    exact (mem_act_rowAt σ plusAt z z' I' x).mpr ⟨((mem_act_rowAt σ plusAt z z' I x).mp hx).1, h1⟩
  · intro hx
    have h1 := hc I' hI' I hI x hx
    exact (mem_act_rowAt σ plusAt z z' I x).mpr ⟨((mem_act_rowAt σ plusAt z z' I' x).mp hx).1, h1⟩

/-- **The activity of a node occurrence**: the active sites of its pair in the union of its windows. -/
def nodeAct (σ : SInfo L) (plusAt : ℕ → Config L) (z z' : Config L) : Set ℤ :=
  {x | DiffZ (plusAt σ.clock) z z' x ∧ ∃ I ∈ σ.wins, I.lo ≤ x ∧ x ≤ I.hi}

/-- **Under `WinsCover`, every copy's active set is the node's activity.** -/
theorem act_eq_nodeAct {σ : SInfo L} {plusAt : ℕ → Config L} {z z' : Config L}
    (hc : WinsCover σ plusAt z z') {h : KRow} (hh : h ∈ krows σ plusAt z z') :
    (act h : Set ℤ) = nodeAct σ plusAt z z' := by
  rw [krows_eq, List.mem_map] at hh
  obtain ⟨I, hI, rfl⟩ := hh
  ext x
  simp only [Finset.mem_coe, nodeAct, Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨hd, h1⟩ := (mem_act_rowAt σ plusAt z z' I x).mp hx
    exact ⟨hd, I, hI, h1⟩
  · rintro ⟨hd, I', hI', h1⟩
    have hx' : x ∈ act (rowAt σ plusAt z z' I') := (mem_act_rowAt σ plusAt z z' I' x).mpr ⟨hd, h1⟩
    exact (mem_act_rowAt σ plusAt z z' I x).mpr ⟨hd, hc I' hI' I hI x hx'⟩

/-- **`WinsCover` from a common core**: if the pair's active sites inside the windows lie in a set `B` that
every window contains (paper: `B` = the principal booking), the cover holds. -/
theorem winsCover_of_core {σ : SInfo L} {plusAt : ℕ → Config L} {z z' : Config L} (B : Set ℤ)
    (hB : ∀ I ∈ σ.wins, ∀ x ∈ B, I.lo ≤ x ∧ x ≤ I.hi)
    (hD : ∀ I ∈ σ.wins, ∀ x, x ∈ act (rowAt σ plusAt z z' I) → x ∈ B) : WinsCover σ plusAt z z' :=
  fun I hI I' hI' x hx => hB I' hI' x (hD I hI x hx)

/-- A node with at most one window satisfies `WinsCover`. -/
theorem winsCover_of_subsingleton {σ : SInfo L} {plusAt : ℕ → Config L} {z z' : Config L}
    (h : ∀ I ∈ σ.wins, ∀ I' ∈ σ.wins, I = I') : WinsCover σ plusAt z z' := by
  intro I hI I' hI' x hx
  rw [← h I hI I' hI']
  exact ((mem_act_rowAt σ plusAt z z' I x).mp hx).2

/-- **WIN-COVER at every node occurrence of a labeled monomial.** -/
def InWinsL (plusAt : ℕ → Config L) : LEx L → Prop
  | .opq _ => True
  | .un k _ z z' a => (match k with
      | .shell σ _ _ _ _ => WinsCover σ plusAt z z'
      | _ => True) ∧ InWinsL plusAt a
  | .word _ _ _ _ a0 _ _ _ _ as => InWinsL plusAt a0 ∧ ∀ k, InWinsL plusAt (as k)

/-- **All copies of a node occurrence have one active set** under `InWinsL`. -/
theorem act_eq_of_inWins (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ τ : LEx L, InWinsL plusAt τ → ∀ p ∈ shellRows plusAt val τ, ∀ h ∈ p.2, ∀ h' ∈ p.2, act h = act h'
  | .opq _, _, p, hp => by simp [shellRows] at hp
  | .un k S z z' a, hw, p, hp => by
      simp only [shellRows, List.mem_append] at hp
      rcases hp with hp | hp
      · exact act_eq_of_inWins plusAt val a hw.2 p hp
      · cases k with
        | shell σ c κ n cs =>
            simp only [List.mem_singleton] at hp
            subst hp
            intro h hh h' hh'
            have hc : WinsCover σ plusAt z z' := hw.1
            obtain ⟨I, hI, rfl⟩ := List.mem_map.mp (QPBXTCRows.mem_mtrans val _ h hh)
            obtain ⟨I', hI', rfl⟩ := List.mem_map.mp (QPBXTCRows.mem_mtrans val _ h' hh')
            exact act_eq_of_cover hc hI hI'
        | _ => simp at hp
  | .word c S0 z0 z0' a0 m S z z' as, hw, p, hp => by
      simp only [shellRows, List.mem_append, List.mem_flatten, List.mem_ofFn] at hp
      rcases hp with hp | ⟨l, ⟨k, rfl⟩, hp⟩
      · exact act_eq_of_inWins plusAt val a0 hw.1 p hp
      · exact act_eq_of_inWins plusAt val (as k) (hw.2 k) p hp

/-- **And every copy's active set is its node occurrence's activity** (the shared `act` IS the node's
activity): under `InWinsL`, each pair `(σ, rows)` of `shellRows` comes from a pair `(z, z′)` with
`WinsCover` and every row's active set equal to `nodeAct σ plusAt z z'`. -/
theorem act_nodeAct_of_inWins (plusAt : ℕ → Config L) (val : KRow → ℝ) :
    ∀ τ : LEx L, InWinsL plusAt τ → ∀ p ∈ shellRows plusAt val τ, ∃ z z' : Config L,
      WinsCover p.1 plusAt z z' ∧ ∀ h ∈ p.2, (act h : Set ℤ) = nodeAct p.1 plusAt z z'
  | .opq _, _, p, hp => by simp [shellRows] at hp
  | .un k S z z' a, hw, p, hp => by
      simp only [shellRows, List.mem_append] at hp
      rcases hp with hp | hp
      · exact act_nodeAct_of_inWins plusAt val a hw.2 p hp
      · cases k with
        | shell σ c κ n cs =>
            simp only [List.mem_singleton] at hp
            subst hp
            have hc : WinsCover σ plusAt z z' := hw.1
            exact ⟨z, z', hc, fun h hh => act_eq_nodeAct hc (QPBXTCRows.mem_mtrans val _ h hh)⟩
        | _ => simp at hp
  | .word c S0 z0 z0' a0 m S z z' as, hw, p, hp => by
      simp only [shellRows, List.mem_append, List.mem_flatten, List.mem_ofFn] at hp
      rcases hp with hp | ⟨l, ⟨k, rfl⟩, hp⟩
      · exact act_nodeAct_of_inWins plusAt val a0 hw.1 p hp
      · exact act_nodeAct_of_inWins plusAt val (as k) (hw.2 k) p hp

/-- A site of a set lies in its hull `QPBXT.ivOf`. -/
theorem w8_mem_ivOf {W : Finset (Fin L)} {x : Fin L} (hx : x ∈ W) :
    (QPBXT.ivOf W).lo ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ (QPBXT.ivOf W).hi := by
  have h : W.Nonempty := ⟨x, hx⟩
  unfold QPBXT.ivOf
  simp only [h, ↓reduceDIte]
  exact ⟨by exact_mod_cast Fin.le_def.1 (W.min'_le x hx), by exact_mod_cast Fin.le_def.1 (W.le_max' x hx)⟩

/-- **Every row window of a shell tag contains the principal's booking sites** (the first half of the
paper route to `WinsCover`; `l, r ≥ 0`). -/
theorem book_sub_wins (P : Params) (j : ℕ) (Y : GState L) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx) :
    ∀ I ∈ (QPBXT.sinfo P j Y i t).wins, ∀ s : Fin L, s ∈ Y.st.part.phys (Y.st.ord.entry i).book →
      I.lo ≤ (s.val : ℤ) ∧ (s.val : ℤ) ≤ I.hi := by
  intro I hI s hs
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hI
  refine w8_mem_ivOf ?_
  rw [QLWin.mem_winS]
  have h := I1RPShell.lohi_of_mem (Y.st.part.mem_phys.mp hs)
  exact ⟨by omega, by omega⟩

/-- **`WinsCover` at a tag of the run from the principal's diagonality off its booking**: if every active site
of the pair inside a window is a booking site, the cover holds. -/
theorem winsCover_sinfo (P : Params) (j : ℕ) (Y : GState L) (i : Y.st.ord.idx) (t : ShellIx Y.st.aIdx)
    (plusAt : ℕ → Config L) (z z' : Config L)
    (hD : ∀ I ∈ (QPBXT.sinfo P j Y i t).wins, ∀ x, x ∈ act (rowAt (QPBXT.sinfo P j Y i t) plusAt z z' I) →
      ∃ s : Fin L, s ∈ Y.st.part.phys (Y.st.ord.entry i).book ∧ (s.val : ℤ) = x) :
    WinsCover (QPBXT.sinfo P j Y i t) plusAt z z' := by
  refine winsCover_of_core {x | ∃ s : Fin L, s ∈ Y.st.part.phys (Y.st.ord.entry i).book ∧ (s.val : ℤ) = x}
    ?_ hD
  rintro I hI x ⟨s, hs, rfl⟩
  exact book_sub_wins P j Y i t I hI s hs

end Pure

section Family
variable (F : RuleFam) (γ : ℝ) (cut : CutFam F γ)

/-- **ACT-IN-WINS (frozen; the content of `ActWinR`)**: at every surviving term of every capped shell, every
node occurrence of the shadow satisfies `WinsCover`. Paper route: `QR_M7_log.md` §9 (windows contain the
principal booking; the principal's labeled block is diagonal off it). -/
def ActInWinsR : Prop :=
  ∀ (L : ℕ) (ω : Disorder) (j : ℕ) (i : (St F γ ω L j).ord.idx)
    (t : ShellIx (St F γ ω L j).aIdx), CapFail F γ L ω j i t →
      ∀ τ ∈ ltYCx F γ cut L ω j i t, lEvalC τ ≠ 0 → InWinsL (plusRun F γ ω L) (toL τ)

variable {F γ cut}

/-- **`ActWinR` from `ActInWinsR`** (every family and cut). -/
theorem actWinR_of_inWins (h : ActInWinsR F γ cut) : ActWinR F γ cut := by
  intro L ω j i t hf τ hτ hne p hp hh hhm hh' hhm'
  exact act_eq_of_inWins _ _ _ (h L ω j i t hf τ hτ hne) p hp hh hhm hh' hhm'

/-- **The shared active set is the node's activity** at every node of every surviving term. -/
theorem act_nodeAct_F (h : ActInWinsR F γ cut) {L : ℕ} {ω : Disorder} {j : ℕ}
    {i : (St F γ ω L j).ord.idx} {t : ShellIx (St F γ ω L j).aIdx} (hf : CapFail F γ L ω j i t)
    {τ : CLEx L} (hτ : τ ∈ ltYCx F γ cut L ω j i t) (hne : lEvalC τ ≠ 0)
    {p : SInfo L × List KRow}
    (hp : p ∈ shellRows (plusRun F γ ω L) (QPT2RL.actRow F γ L ω) (toL τ)) :
    ∃ z z' : Config L, WinsCover p.1 (plusRun F γ ω L) z z' ∧
      ∀ h ∈ p.2, (act h : Set ℤ) = nodeAct p.1 (plusRun F γ ω L) z z' :=
  act_nodeAct_of_inWins _ _ _ (h L ω j i t hf τ hτ hne) p hp

end Family

end QRM7
