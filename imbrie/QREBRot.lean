import imbrie.QRM5Split
import imbrie.QPT2CatCode
import imbrie.QPT2Code
import imbrie.QPBXTerms
import imbrie.QPBXRec
import imbrie.QPBXEncF
import imbrie.QPBXEncFRun
import imbrie.QPBXEncFRec
import imbrie.QPBXEncFOps
import imbrie.QPBXFlowBits
import imbrie.QPBXEncFInjDec
import imbrie.QPBXLabRec
import imbrie.QPBXR1
import imbrie.QPCodexShellAddress

/-! # QREBRot · W1: rotation ports as a gap chain (part 1: the chain and the generic writer)

Round of 2026-12-09, item W1 of `QREB_workorder.md`. New file only.

**The chain.** The charge `a ⊆ A` of one side of a `conj T` (`A = ndS T`) splits into groups, one per
maximal run of `A` (`QPBXEncF.grp`). The old encoder writes one port per group, every offset taken
from the same cursor (`portsG`). The chain writes the groups sorted by their minima (`lead`, the
*leaders*), as ONE nested list of word nodes: the node of the group with leader `m` sits at offset
`m - p` from the previous leader `p` (the cursor for the first), and carries the group's port at
offset `0` and the rest of the chain:
```
chainL G p []        = []
chainL G p (m :: ms) = [.node (m - p) .word (portOf m (G m) :: chainL G m ms) []]
```
`ret` restores the cursor, so the absolute port positions are those of `portsG`; the XORs are the
same, in leader order.

Proved here (all for every charge inside `A`):
* `chainP_inj`: the chain determines the charge (`portsG_inj` for the chain);
* `PS_chainP`: the two-pass trace of the chain is the XOR by the charge (`PS_portsG` for the chain);
* `winL_chainP`, `lenL_chainP`: same window bits as `portsG`, twice its operations;
* `bitsL_chainP`: the numeric bits are the gap sum `gapBits c (leaders)`.

**The generic writer** (`flP pw`): `QPBXEncF.flF` with the two `conj` port lists written by `pw`.
`flP_portsG`: `flP portsG = flF`. The revised flows are `flQ := flP chainP`. -/

set_option autoImplicit false
noncomputable section
open scoped Classical
open MBL ImbrieModel QPT2Cat QPT2Code QPBXT
open QPBXEncF hiding bitsF
open QPBXFlowBits QPBXEncFInj QPBXLabRec QPBXR1

namespace QREBRot

/-! ## 1. Leaders and groups -/

/-- **The leaders of a charge**: the least charged site of each group (each run of `A`). -/
def lead (A ch : Finset ℤ) : Finset ℤ := ch.filter fun x => ∀ y ∈ ch, sameRun A x y → x ≤ y

/-- The group of the charge `ch` around the site `m`. -/
def grpAt (A ch : Finset ℤ) (m : ℤ) : Finset ℤ := ch.filter fun y => sameRun A m y

theorem lead_sub (A ch : Finset ℤ) : lead A ch ⊆ ch := Finset.filter_subset _ _

theorem grpAt_sub (A ch : Finset ℤ) (m : ℤ) : grpAt A ch m ⊆ ch := Finset.filter_subset _ _

/-- Every charged site inside `A` lies in the group of some leader. -/
theorem mem_lead_cover {A ch : Finset ℤ} (h : ch ⊆ A) {x : ℤ} (hx : x ∈ ch) :
    ∃ m ∈ lead A ch, x ∈ grpAt A ch m := by
  have hne : (ch.filter fun y => sameRun A x y).Nonempty :=
    ⟨x, Finset.mem_filter.2 ⟨hx, QPBXEncFRec.sameRun_refl (h hx)⟩⟩
  set m := (ch.filter fun y => sameRun A x y).min' hne with hm
  have hmG := Finset.min'_mem _ hne
  rw [← hm] at hmG
  obtain ⟨hmc, hxm⟩ := Finset.mem_filter.1 hmG
  refine ⟨m, Finset.mem_filter.2 ⟨hmc, fun y hy hmy => ?_⟩, Finset.mem_filter.2 ⟨hx,
    QPBXEncFRec.sameRun_symm hxm⟩⟩
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, QPBXEncFRec.sameRun_trans hxm hmy⟩)

/-- A leader is the minimum of its group. -/
theorem lead_le {A ch : Finset ℤ} {m : ℤ} (hm : m ∈ lead A ch) {y : ℤ} (hy : y ∈ grpAt A ch m) :
    m ≤ y := by
  obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
  exact (Finset.mem_filter.1 hm).2 y hy1 hy2

theorem self_mem_grpAt {A ch : Finset ℤ} (hA : ch ⊆ A) {m : ℤ} (hm : m ∈ lead A ch) :
    m ∈ grpAt A ch m :=
  Finset.mem_filter.2 ⟨lead_sub A ch hm, QPBXEncFRec.sameRun_refl (hA (lead_sub A ch hm))⟩

theorem grpAt_nonempty {A ch : Finset ℤ} (hA : ch ⊆ A) {m : ℤ} (hm : m ∈ lead A ch) :
    (grpAt A ch m).Nonempty := ⟨m, self_mem_grpAt hA hm⟩

theorem grpAt_min' {A ch : Finset ℤ} (hA : ch ⊆ A) {m : ℤ} (hm : m ∈ lead A ch) :
    (grpAt A ch m).min' (grpAt_nonempty hA hm) = m :=
  le_antisymm (Finset.min'_le _ _ (self_mem_grpAt hA hm))
    (Finset.le_min' _ _ _ fun _ hy => lead_le hm hy)

/-- Distinct leaders have disjoint groups. -/
theorem grpAt_disj {A ch : Finset ℤ} {m m' : ℤ} (hm : m ∈ lead A ch) (hm' : m' ∈ lead A ch)
    (hne : m ≠ m') : Disjoint (grpAt A ch m) (grpAt A ch m') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  apply hne
  have h1 := (Finset.mem_filter.1 hx).2
  have h2 := (Finset.mem_filter.1 hx').2
  have h12 : sameRun A m m' := QPBXEncFRec.sameRun_trans h1 (QPBXEncFRec.sameRun_symm h2)
  exact le_antisymm ((Finset.mem_filter.1 hm).2 m' (lead_sub A ch hm') h12)
    ((Finset.mem_filter.1 hm').2 m (lead_sub A ch hm) (QPBXEncFRec.sameRun_symm h12))

/-- The group of a leader is a group of `grp`. -/
theorem grpAt_mem_grp {A ch : Finset ℤ} {m : ℤ} (hm : m ∈ lead A ch) : grpAt A ch m ∈ grp A ch :=
  Finset.mem_image.2 ⟨m, lead_sub A ch hm, rfl⟩

/-- Every group of `grp` is the group of a leader. -/
theorem grp_eq_grpAt {A ch : Finset ℤ} (hA : ch ⊆ A) {G : Finset ℤ} (hG : G ∈ grp A ch) :
    ∃ m ∈ lead A ch, G = grpAt A ch m := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hG
  obtain ⟨m, hm, hxm⟩ := mem_lead_cover hA hx
  refine ⟨m, hm, ?_⟩
  have hmx := (Finset.mem_filter.1 hxm).2
  ext y
  simp only [grpAt, Finset.mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy, QPBXEncFRec.sameRun_trans hmx h⟩
  · rintro ⟨hy, h⟩
    exact ⟨hy, QPBXEncFRec.sameRun_trans (QPBXEncFRec.sameRun_symm hmx) h⟩

/-- **The sorted groups are a permutation of the groups.** -/
theorem sortGrp_perm {A ch : Finset ℤ} (hA : ch ⊆ A) :
    (((lead A ch).sort).map (grpAt A ch)).Perm (grp A ch).toList := by
  have hnd : (((lead A ch).sort).map (grpAt A ch)).Nodup := by
    refine List.Nodup.map_on ?_ (Finset.sort_nodup _ _)
    intro m hm m' hm' he
    rw [Finset.mem_sort] at hm hm'
    by_contra hne
    have hd := grpAt_disj hm hm' hne
    rw [he, disjoint_self, Finset.bot_eq_empty] at hd
    have := grpAt_nonempty hA hm'
    rw [hd] at this
    exact Finset.not_nonempty_empty this
  refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)).2 fun G => ?_
  rw [Finset.mem_toList, List.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact grpAt_mem_grp ((Finset.mem_sort _).1 hm)
  · intro hG
    obtain ⟨m, hm, rfl⟩ := grp_eq_grpAt hA hG
    exact ⟨m, (Finset.mem_sort _).2 hm, rfl⟩

theorem card_lead {A ch : Finset ℤ} (hA : ch ⊆ A) : (lead A ch).card = (grp A ch).card := by
  have := (sortGrp_perm hA).length_eq
  rwa [List.length_map, Finset.length_sort, Finset.length_toList] at this

/-! ## 2. The chain -/

/-- **The gap chain** of the groups `G` at the leaders `ms`, from the cursor `p`. -/
def chainL (G : ℤ → Finset ℤ) : ℤ → List ℤ → List Flow
  | _, [] => []
  | p, m :: ms => [.node (m - p) .word (portOf m (G m) :: chainL G m ms) []]

/-- **The chain of one side of a `conj`**: the groups of `ch` (runs of `A`), by increasing leader. -/
def chainP (c : ℤ) (A ch : Finset ℤ) : List Flow := chainL (grpAt A ch) c (lead A ch).sort

/-- The chain is empty or one node. -/
theorem chainL_shape (G : ℤ → Finset ℤ) (p : ℤ) (ms : List ℤ) :
    chainL G p ms = [] ∨ ∃ x, chainL G p ms = [x] ∧ isNode x = true := by
  cases ms with
  | nil => exact Or.inl rfl
  | cons m ms => exact Or.inr ⟨_, rfl, rfl⟩

theorem chainL_inj (G G' : ℤ → Finset ℤ) :
    ∀ (ms ms' : List ℤ) (p : ℤ), chainL G p ms = chainL G' p ms' →
      ms = ms' ∧ ∀ m ∈ ms, G m = G' m
  | [], [], _, _ => ⟨rfl, by simp⟩
  | [], _ :: _, _, h => by simp [chainL] at h
  | _ :: _, [], _, h => by simp [chainL] at h
  | m :: ms, m' :: ms', p, h => by
      obtain ⟨hd, -, hk, -⟩ := Flow.node.inj (List.cons.inj h).1
      have hm : m = m' := by omega
      subst hm
      obtain ⟨hp, hc⟩ := List.cons.inj hk
      obtain ⟨e, he⟩ := chainL_inj G G' ms ms' m hc
      refine ⟨by rw [e], fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact QPBXTCFiber.portOf_inj x hp
      · exact he x hx

/-- **CHAIN-INJ**: the chain determines the charge inside `A`. -/
theorem chainP_inj (c : ℤ) (A a a' : Finset ℤ) (ha : a ⊆ A) (ha' : a' ⊆ A)
    (h : chainP c A a = chainP c A a') : a = a' := by
  obtain ⟨hs, hg⟩ := chainL_inj _ _ _ _ c h
  have hl : lead A a = lead A a' := by
    ext m
    have := congrArg (fun l => m ∈ l) hs
    simp only [Finset.mem_sort] at this
    rw [this]
  have key : ∀ (b b' : Finset ℤ), b ⊆ A → lead A b = lead A b' →
      (∀ m ∈ lead A b, grpAt A b m = grpAt A b' m) → b ⊆ b' := by
    intro b b' hb hl' hg' x hx
    obtain ⟨m, hm, hxm⟩ := mem_lead_cover hb hx
    rw [hg' m hm] at hxm
    exact grpAt_sub A b' m hxm
  refine Finset.Subset.antisymm (key a a' ha hl fun m hm => hg m ((Finset.mem_sort _).2 hm))
    (key a' a ha' hl.symm fun m hm => (hg m ((Finset.mem_sort _).2 (hl ▸ hm))).symm)

/-! ## 3. Trace, window, operations, bits -/

/-- The running label after the XORs of a list of groups. -/
def flips (r : ℤ → Bool) (l : List (Finset ℤ)) : ℤ → Bool := l.foldl flipSet r

/-- The two-pass trace of a chain: the XORs of its groups, undone in the reversed pass. -/
theorem PS_chainL (G : ℤ → Finset ℤ) :
    ∀ (ms : List ℤ) (p : ℤ) (r : ℤ → Bool),
      PS (chainL G p ms) (chainL G p ms) p r (flips r (ms.map G)) []
  | [], p, r => PS_nil p r
  | m :: ms, p, r => by
      have h1 := QPBXEncFRec.PS_portOf m (G m) r
      have h2 := PS_chainL G ms m (flipSet r (G m))
      have h3 := PS_append h1 h2
      simp only [List.singleton_append, List.append_nil] at h3
      have h4 : PS (portOf m (G m) :: chainL G m ms) (portOf m (G m) :: chainL G m ms) (p + (m - p))
          r (flips (flipSet r (G m)) (ms.map G)) [] := by
        rw [show p + (m - p) = m by ring]
        exact h3
      exact PS_node (m - p) h4

theorem flips_eq : ∀ (l : List (Finset ℤ)), l.Pairwise Disjoint →
    ∀ (r : ℤ → Bool) (ch : Finset ℤ), (∀ x, x ∈ ch ↔ ∃ G ∈ l, x ∈ G) → flips r l = flipSet r ch
  | [], _, r, ch, hch => by
      funext x
      have : x ∉ ch := fun hx => by simpa using (hch x).1 hx
      simp [flips, flipSet, this]
  | G :: l, hp, r, ch, hch => by
      rw [List.pairwise_cons] at hp
      set ch' := ch.filter fun x => ∃ G' ∈ l, x ∈ G' with hch'd
      have hch' : ∀ x, x ∈ ch' ↔ ∃ G' ∈ l, x ∈ G' := by
        intro x
        rw [hch'd, Finset.mem_filter, hch x]
        constructor
        · exact fun h => h.2
        · rintro ⟨G', hG', hx⟩
          exact ⟨⟨G', List.mem_cons_of_mem _ hG', hx⟩, G', hG', hx⟩
      have hd : Disjoint G ch' := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨G', hG', hx2⟩ := (hch' x).1 hx'
        exact Finset.disjoint_left.1 (hp.1 G' hG') hx hx2
      have hu : G ∪ ch' = ch := by
        ext x
        rw [Finset.mem_union, hch' x, hch x]
        simp
      have e : flips r (G :: l) = flips (flipSet r G) l := rfl
      rw [e, flips_eq l hp.2 (flipSet r G) ch' hch', QPBXEncFRec.flipSet_union r G ch' hd, hu]

/-- **The chain XORs exactly the charge.** -/
theorem flips_chainP {A ch : Finset ℤ} (hA : ch ⊆ A) (r : ℤ → Bool) :
    flips r (((lead A ch).sort).map (grpAt A ch)) = flipSet r ch := by
  refine flips_eq _ ?_ r ch fun x => ?_
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (Finset.sort_nodup _ _)
    intro m m' hm hm' hne
    exact grpAt_disj ((Finset.mem_sort _).1 hm) ((Finset.mem_sort _).1 hm') hne
  · constructor
    · intro hx
      obtain ⟨m, hm, hxm⟩ := mem_lead_cover hA hx
      exact ⟨_, List.mem_map.2 ⟨m, (Finset.mem_sort _).2 hm, rfl⟩, hxm⟩
    · rintro ⟨G, hG, hx⟩
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hG
      exact grpAt_sub A ch m hx

/-- **PS-CHAIN**: both passes of a chain side, an XOR by the charge undone in the reversed pass. -/
theorem PS_chainP (c : ℤ) (A ch : Finset ℤ) (h : ch ⊆ A) (r : ℤ → Bool) :
    PS (chainP c A ch) (chainP c A ch) c r (flipSet r ch) [] := by
  have := PS_chainL (grpAt A ch) (lead A ch).sort c r
  rwa [flips_chainP h] at this

theorem winF_portOf_any (c c' : ℤ) (ch : Finset ℤ) :
    QPBXFlow.winF (portOf c ch) = QPBXFlow.winF (portOf c' ch) := by
  unfold portOf
  split_ifs <;> simp [QPBXFlow.winF_port]

theorem winL_chainL (G : ℤ → Finset ℤ) : ∀ (ms : List ℤ) (p : ℤ),
    QPBXFlow.winL (chainL G p ms) = (ms.map fun m => QPBXFlow.winF (portOf 0 (G m))).sum
  | [], _ => QPBXFlow.winL_nil
  | m :: ms, p => by
      rw [chainL, QPBXFlow.winL_cons, QPBXFlow.winF_node_word, QPBXFlow.winL_cons,
        winL_chainL G ms m, QPBXFlow.winL_nil, winF_portOf_any m 0]
      simp

theorem winL_ports_map (c : ℤ) : ∀ l : List (Finset ℤ),
    QPBXFlow.winL (l.map (portOf c)) = (l.map fun G => QPBXFlow.winF (portOf 0 G)).sum
  | [] => QPBXFlow.winL_nil
  | G :: l => by
      rw [List.map_cons, QPBXFlow.winL_cons, winL_ports_map c l, winF_portOf_any c 0]
      simp

/-- **WIN-CHAIN**: the chain has the window bits of the old ports. -/
theorem winL_chainP {A ch : Finset ℤ} (hA : ch ⊆ A) (c : ℤ) :
    QPBXFlow.winL (chainP c A ch) = QPBXFlow.winL (portsG c A ch) := by
  rw [chainP, winL_chainL, portsG, winL_ports_map]
  have := ((sortGrp_perm hA).map fun G => QPBXFlow.winF (portOf 0 G)).sum_eq
  rw [List.map_map] at this
  exact this

theorem lenL_chainL (G : ℤ → Finset ℤ) : ∀ (ms : List ℤ) (p : ℤ),
    QPBXFlowOps.lenL (chainL G p ms) = 8 * ms.length
  | [], _ => QPBXFlowOps.lenL_nil
  | m :: ms, p => by
      rw [chainL, QPBXFlowOps.lenL_cons, QPBXFlowOps.len_node_word, QPBXFlowOps.lenL_cons,
        QPBXFlowOps.len_portOf, lenL_chainL G ms m, QPBXFlowOps.lenL_nil]
      simp only [List.length_nil, List.length_cons]
      ring

/-- **OPS-CHAIN**: a chain costs twice the operations of the old ports. -/
theorem lenL_chainP {A ch : Finset ℤ} (hA : ch ⊆ A) (c : ℤ) :
    QPBXFlowOps.lenL (chainP c A ch) = 2 * QPBXFlowOps.lenL (portsG c A ch) := by
  rw [chainP, lenL_chainL, QPBXEncFOps.lenL_portsG, Finset.length_sort, card_lead hA]
  ring

/-- The gap sum of a sorted leader list, from the cursor `p`. -/
def gapBits : ℤ → List ℤ → ℕ
  | _, [] => 0
  | p, m :: ms => nbits (m - p).natAbs + gapBits m ms

theorem bitsL_chainL (G : ℤ → Finset ℤ) :
    ∀ (ms : List ℤ) (p : ℤ), (∀ m ∈ ms, ∀ h : (G m).Nonempty, (G m).min' h = m) →
      bitsL (chainL G p ms) = gapBits p ms
  | [], _, _ => bitsL_nil
  | m :: ms, p, hG => by
      have hp : bitsF (portOf m (G m)) = 0 := by
        unfold portOf
        split_ifs with h
        · rw [bitsF_port, hG m List.mem_cons_self h, sub_self]
          simp [nbits]
        · rw [bitsF_port]
          simp [nbits]
      rw [chainL, bitsL_cons, bitsF_node_word, bitsL_cons, hp,
        bitsL_chainL G ms m (fun x hx => hG x (List.mem_cons_of_mem _ hx)), bitsL_nil, gapBits]
      simp [rbits]

/-- **BITS-CHAIN**: the numeric bits of a chain are the gaps between its sorted leaders. -/
theorem bitsL_chainP {A ch : Finset ℤ} (hA : ch ⊆ A) (c : ℤ) :
    bitsL (chainP c A ch) = gapBits c (lead A ch).sort :=
  bitsL_chainL _ _ _ fun _ hm _ => grpAt_min' hA ((Finset.mem_sort _).1 hm)

/-! ## 4. The encoder with a free `conj` port writer -/

/-- A writer of the ports of one `conj` side: cursor, `ndS T`, charge. -/
abbrev Wr := ℤ → Finset ℤ → Finset ℤ → List Flow

/-- Two-pass flows with the outgoing running label. -/
abbrev Pass := List Flow × List Flow × (ℤ → Bool)

section Enc
variable {L : ℕ}

/-- **A `conj T` node with the writer `pw`** (`conjF` at `pw = portsG`). -/
def conjP (pw : Wr) (T : Op L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → Pass) : Pass :=
  let a := chI ∩ (U ∩ ndS T)
  let b := chO ∩ (U ∩ ndS T)
  let x := slot (flipSet r a)
  (pw c (ndS T) a ++ x.1 ++ pw c (ndS T) b, pw c (ndS T) a ++ x.2.1 ++ pw c (ndS T) b,
    flipSet x.2.2 b)

/-- A unary node with the writer `pw`. -/
def unP (pw : Wr) (k : UKind L) (U chI chO : Finset ℤ) (c : ℤ) (r : ℤ → Bool)
    (slot : (ℤ → Bool) → Pass) : Pass :=
  match k with
  | .conj T => conjP pw T U chI chO c r slot
  | _ => slot r

/-- **The charge-flow encoder with the `conj` writer `pw`** (`flF` verbatim otherwise). -/
def flP (pw : Wr) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) : LEx L → List ℕ → ℤ → (ℤ → Bool) → Pass
  | .opq e, pos, c, r =>
      let ch := g.chI pos ∩ (U ∩ ndS (TEx.teval e))
      ([portOf c ch], [portOf c ch], flipSet r ch)
  | .un k S z z' a, pos, c, r =>
      unP pw k U (g.chI pos) (g.chO pos) c r fun r0 =>
        slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt k)) (tgt S z' (slotPlus plusAt k))
          (fun c' r' => flP pw plusAt val keep U g a (pos ++ [0]) c' r')
          (nodeRows plusAt val keep k z z')
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r =>
      let fac : Fin (m + 1) → ℤ → (ℤ → Bool) → Pass := fun j =>
        Fin.cases
          (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flP pw plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            fun _ => [])
          (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
            (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
            (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
            (fun c'' r'' => flP pw plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
          j
      let anc : Fin (m + 1) → ℤ := fun j =>
        Fin.cases
          (if h : (img S0).Nonempty then (img S0).min' h else (QPBXW3.anch a0).getD c)
          (fun k => if h : (img (S k)).Nonempty then (img (S k)).min' h
            else (QPBXW3.anch (as k)).getD c) j
      let rch : Fin (m + 1) → Finset ℤ := fun j =>
        Fin.cases (img S0 ∪ reachF U a0) (fun k => img (S k) ∪ reachF U (as k)) j
      let e : Fin (m + 1) → Fin (m + 1) → Bool := fun j j' =>
        decide (j ≠ j') && decide (rch j ∩ rch j').Nonempty &&
          pbF (fun i => g.side (pos ++ [i])) j.val j'.val
      let sp := QPBXLab.spineO fac anc (topoF e anc) c r
      (hdrF g pos m ++ sp.1, hdrF g pos m ++ sp.2.1, sp.2.2)

/-- The revised flows: the `conj` ports as gap chains. -/
abbrev flQ := @flP L chainP

variable (pw : Wr) (plusAt : ℕ → Config L) (val : KRow → ℝ) (keep : SInfo L → KRow → Bool)

/-- The factors of a word under the writer `pw`. -/
def facP (U : Finset ℤ) (g : Gd) (pos : List ℕ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) {m : ℕ} (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) : Fin (m + 1) → ℤ → (ℤ → Bool) → Pass :=
  fun j =>
    Fin.cases
      (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
        (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flP pw plusAt val keep U g a0 (pos ++ [0]) c'' r'')
        fun _ => [])
      (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
        (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
        (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => flP pw plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
      j

theorem flP_word (U : Finset ℤ) (g : Gd) (c0 : ℝ) (S0 : Finset (Fin L)) (z0 z0' : Config L)
    (a0 : LEx L) (m : ℕ) (S : Fin m → Finset (Fin L)) (z z' : Fin m → Config L)
    (as : Fin m → LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool) :
    flP pw plusAt val keep U g (.word c0 S0 z0 z0' a0 m S z z' as) pos c r =
      (hdrF g pos m ++ (QPBXLab.spineO (facP pw plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as)) (ancW c S0 a0 S as))
          c r).1,
        hdrF g pos m ++ (QPBXLab.spineO (facP pw plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as)) (ancW c S0 a0 S as))
          c r).2.1,
        (QPBXLab.spineO (facP pw plusAt val keep U g pos S0 z0 z0' a0 S z z' as)
          (ancW c S0 a0 S as)
          (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as)) (ancW c S0 a0 S as))
          c r).2.2) := by
  rw [flP]
  rfl

/-- **The old encoder is the writer `portsG`.** -/
theorem flP_portsG (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      flP portsG plusAt val keep U g τ pos c r = flF plusAt val keep U g τ pos c r
  | .opq e, pos, c, r => by rw [flP, flF]
  | .un k S z z' a, pos, c, r => by
      have ih : (fun c' r' => flP portsG plusAt val keep U g a (pos ++ [0]) c' r') =
          (fun c' r' => flF plusAt val keep U g a (pos ++ [0]) c' r') :=
        funext fun c' => funext fun r' => flP_portsG U g a (pos ++ [0]) c' r'
      rw [flP, flF, ih]
      cases k <;> rfl
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r => by
      have hfac : facP portsG plusAt val keep U g pos S0 z0 z0' a0 S z z' as =
          facW plusAt val keep U g pos S0 z0 z0' a0 S z z' as := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · have ih : (fun c'' r'' => flP portsG plusAt val keep U g a0 (pos ++ [0]) c'' r'') =
              (fun c'' r'' => flF plusAt val keep U g a0 (pos ++ [0]) c'' r'') :=
            funext fun c'' => funext fun r'' => flP_portsG U g a0 (pos ++ [0]) c'' r''
          simp only [facP, facW, Fin.cases_zero, ih]
        · have ih : (fun c'' r'' => flP portsG plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'') =
              (fun c'' r'' => flF plusAt val keep U g (as k) (pos ++ [k.val + 1]) c'' r'') :=
            funext fun c'' => funext fun r'' => flP_portsG U g (as k) (pos ++ [k.val + 1]) c'' r''
          simp only [facP, facW, Fin.cases_succ, ih]
      rw [flP_word, flF_word, hfac]

end Enc

/-! ## 5. The running labels do not depend on the writer -/

section Lab
variable {L : ℕ}
open QPCodex.ShellAddress

theorem slot_lab (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ) (inner inner' : ℤ → (ℤ → Bool) → Pass)
    (rows rows' : ℤ → List (ℕ × ℤ × ℕ)) (h : ∀ c r, (inner c r).2.2 = (inner' c r).2.2) :
    (slotF o c r W T T' inner rows).2.2 = (slotF o c r W T T' inner' rows').2.2 := by
  rw [slotF_snd_snd, slotF_snd_snd, h]

theorem coll_lab (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner inner' : ℤ → (ℤ → Bool) → Pass) (h : ∀ c r, (inner c r).2.2 = (inner' c r).2.2) :
    (collF o j c r W T T' inner).2.2 = (collF o j c r W T T' inner').2.2 := by
  rw [collF_snd_snd, collF_snd_snd, slot_lab o c _ W T T' inner inner' _ _ h]

theorem spine_lab {m : ℕ} (f f' : Fin m → ℤ → (ℤ → Bool) → Pass) (a : Fin m → ℤ)
    (h : ∀ k c r, (f k c r).2.2 = (f' k c r).2.2) :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      (QPBXLab.spineO f a ks p r).2.2 = (QPBXLab.spineO f' a ks p r).2.2
  | [], _, _ => rfl
  | k :: ks, p, r => by
      simp only [QPBXLab.spineO]
      rw [h k (a k) r]
      exact spine_lab f f' a h ks (a k) _

/-- **The running labels of every writer are those of the residual pass** (any rows, any values). -/
theorem flP_lab_res (pw : Wr) (plusAt : ℕ → Config L) (v v' : KRow → ℝ)
    (k k' : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (flP pw plusAt v k U g τ pos c r).2.2 = (residualPass plusAt v' k' U g τ pos c r).2.2
  | .opq e, pos, c, r => by rw [flP, residualPass, flF]
  | .un kd S z z' a, pos, c, r => by
      have ih := fun c' r' => flP_lab_res pw plusAt v v' k k' U g a (pos ++ [0]) c' r'
      rw [flP, residualPass]
      by_cases hk : isShell kd = true
      · simp only [hk, ite_true]
        cases kd <;> simp only [isShell, Bool.false_eq_true] at hk
        simp only [unP]
        rw [slotF_snd_snd]
        simp only [withoutSlot, entry, ih]
      · simp only [hk, Bool.false_eq_true, ite_false]
        cases kd with
        | conj T =>
            simp only [unP, conjP, unF, conjF]
            rw [slot_lab _ c _ _ _ _ _ _ _ _ ih]
        | pinch => exact slot_lab _ c _ _ _ _ _ _ _ _ ih
        | offd => exact slot_lab _ c _ _ _ _ _ _ _ _ ih
        | note _ => exact slot_lab _ c _ _ _ _ _ _ _ _ ih
        | shell => simp [isShell] at hk
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flP_word, residualPass]
      show _ = (QPBXLab.spineO _ _ _ c r).2.2
      apply spine_lab
      intro j c' r'
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [facP, Fin.cases_zero]
        exact slot_lab _ _ _ _ _ _ _ _ _ _ fun c'' r'' =>
          flP_lab_res pw plusAt v v' k k' U g a0 _ c'' r''
      · simp only [facP, Fin.cases_succ]
        exact coll_lab _ _ _ _ _ _ _ _ _ fun c'' r'' =>
          flP_lab_res pw plusAt v v' k k' U g (as i) _ c'' r''

/-- Two writers (and any rows) leave the same running labels. -/
theorem flP_lab (pw pw' : Wr) (plusAt : ℕ → Config L) (v v' : KRow → ℝ)
    (k k' : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) (τ : LEx L) (pos : List ℕ) (c : ℤ)
    (r : ℤ → Bool) : (flP pw plusAt v k U g τ pos c r).2.2 = (flP pw' plusAt v' k' U g τ pos c r).2.2 := by
  rw [flP_lab_res pw plusAt v v k k U g, flP_lab_res pw' plusAt v' v k' k U g]

end Lab

/-! ## 6. The rotation functional and the exchange identity -/

section Rot
variable {L : ℕ}
open QPCodex.ShellAddress

/-- A per-operation statistic of a list of flows (`bitsL` at `fbits`, `winL` at `wlen`, `lenL` at `1`). -/
def st (h : QPT2Cat.Op → ℕ) (fs : List Flow) : ℕ := ((compileL fs).map h).sum

theorem st_nil (h : QPT2Cat.Op → ℕ) : st h [] = 0 := by simp [st, compileL]

theorem st_append (h : QPT2Cat.Op → ℕ) (fs fs' : List Flow) : st h (fs ++ fs') = st h fs + st h fs' := by
  simp [st, QPBXR1.compileL_append]

theorem st_pair (h : QPT2Cat.Op → ℕ) (x y : Flow) : st h [x, y] = st h [x] + st h [y] := by
  rw [show [x, y] = [x] ++ [y] from rfl, st_append]

theorem st_node (h : QPT2Cat.Op → ℕ) (d : ℤ) (kids : List Flow) (rows : List (ℕ × ℤ × ℕ)) :
    st h [.node d .word kids rows] =
      (h .push + h (.move d) + h .copyRL + ((rowOps rows).map h).sum + h .ret) + st h kids := by
  simp [st, compileL, QPT2Code.compile, QPT2Code.Kind.pre, QPT2Code.Kind.post]
  ring

theorem st_win (fs : List Flow) : st wlen fs = QPBXFlow.winL fs := rfl
theorem st_len (fs : List Flow) : st (fun _ => 1) fs = QPBXFlowOps.lenL fs := by
  simp [st, QPBXFlowOps.lenL]

/-- The rotation part of a spine: each factor's own rotation cost, the labels threaded by `f`. -/
def spineRot {m : ℕ} (f : Fin m → ℤ → (ℤ → Bool) → Pass) (pf : Fin m → ℤ → (ℤ → Bool) → ℕ)
    (a : Fin m → ℤ) : List (Fin m) → ℤ → (ℤ → Bool) → ℕ
  | [], _, _ => 0
  | k :: ks, _, r => pf k (a k) r + spineRot f pf a ks (a k) (f k (a k) r).2.2

/-- **The rotation functional**: the weight `wt c (ndS T) a` of both sides of every `conj` node, along
the residual traversal (cursors and running labels of `QPCodex.ShellAddress.residualPass`). -/
noncomputable def rotR (wt : ℤ → Finset ℤ → Finset ℤ → ℕ) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    LEx L → List ℕ → ℤ → (ℤ → Bool) → ℕ
  | .opq _, _, _, _ => 0
  | .un k S z z' a, pos, c, r =>
    let pf := fun r0 : ℤ → Bool => rotR wt plusAt v keep U g a (pos ++ [0]) (entry (img S) c)
      (flipSet r0 (chargeOf r0 (img S)
        (if g.ori pos then tgt S z' (slotPlus plusAt k) else tgt S z (slotPlus plusAt k))))
    match k with
    | .conj T => wt c (ndS T) (g.chI pos ∩ (U ∩ ndS T)) + wt c (ndS T) (g.chO pos ∩ (U ∩ ndS T)) +
        pf (flipSet r (g.chI pos ∩ (U ∩ ndS T)))
    | _ => pf r
  | .word _ S0 z0 z0' a0 m S z z' as, pos, c, r =>
    let fac : Fin (m + 1) → ℤ → (ℤ → Bool) → Pass := Fin.cases
      (fun c' r' => slotF (g.ori (pos ++ [0])) c' r' (img S0)
        (tgt S0 z0 (plusAt 0)) (tgt S0 z0' (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g a0 (pos ++ [0]) c'' r'') fun _ => [])
      (fun k c' r' => collF (g.ori (pos ++ [k.val + 1]))
        (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k))) c' r' (img (S k))
        (tgt (S k) (z k) (plusAt 0)) (tgt (S k) (z' k) (plusAt 0))
        (fun c'' r'' => residualPass plusAt v keep U g (as k) (pos ++ [k.val + 1]) c'' r''))
    let pfac : Fin (m + 1) → ℤ → (ℤ → Bool) → ℕ := Fin.cases
      (fun c' r' => rotR wt plusAt v keep U g a0 (pos ++ [0]) (entry (img S0) c')
        (flipSet r' (chargeOf r' (img S0)
          (if g.ori (pos ++ [0]) then tgt S0 z0' (plusAt 0) else tgt S0 z0 (plusAt 0)))))
      (fun k c' r' =>
        let r1 := flipSet r' (g.chI (pos ++ [k.val + 1]) ∩ (img (S k) ∪ usubF (as k)))
        rotR wt plusAt v keep U g (as k) (pos ++ [k.val + 1]) (entry (img (S k)) c')
          (flipSet r1 (chargeOf r1 (img (S k))
            (if g.ori (pos ++ [k.val + 1]) then tgt (S k) (z' k) (plusAt 0)
              else tgt (S k) (z k) (plusAt 0)))))
    spineRot fac pfac (ancW c S0 a0 S as)
      (topoF (edgeW (fun i => g.side (pos ++ [i])) (rchW U S0 a0 S as)) (ancW c S0 a0 S as)) c r

/-- Exchange at one slot: only the child's flows differ (same exit label). -/
theorem slot_st (h : QPT2Cat.Op → ℕ) (o : Bool) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner inner' : ℤ → (ℤ → Bool) → Pass) (rows : ℤ → List (ℕ × ℤ × ℕ))
    (hl : (inner (entry W c) (flipSet r (chargeOf r W (if o then T' else T)))).2.2 =
      (inner' (entry W c) (flipSet r (chargeOf r W (if o then T' else T)))).2.2) :
    st h (slotF o c r W T T' inner rows).1 +
        st h (inner' (entry W c) (flipSet r (chargeOf r W (if o then T' else T)))).1 =
      st h (slotF o c r W T T' inner' rows).1 +
        st h (inner (entry W c) (flipSet r (chargeOf r W (if o then T' else T)))).1 ∧
    st h (slotF o c r W T T' inner rows).2.1 +
        st h (inner' (entry W c) (flipSet r (chargeOf r W (if o then T' else T)))).2.1 =
      st h (slotF o c r W T T' inner' rows).2.1 +
        st h (inner (entry W c) (flipSet r (chargeOf r W (if o then T' else T)))).2.1 := by
  unfold entry at hl ⊢
  unfold slotF
  dsimp only
  rw [hl]
  generalize (if h : W.Nonempty then W.min' h else c) = c' at hl ⊢
  constructor <;>
  · simp only [st_pair, st_node, st_append]
    omega

theorem coll_st (h : QPT2Cat.Op → ℕ) (o : Bool) (j : Finset ℤ) (c : ℤ) (r : ℤ → Bool) (W T T' : Finset ℤ)
    (inner inner' : ℤ → (ℤ → Bool) → Pass)
    (hl : (inner (entry W c) (flipSet (flipSet r j) (chargeOf (flipSet r j) W (if o then T' else T)))).2.2 =
      (inner' (entry W c) (flipSet (flipSet r j) (chargeOf (flipSet r j) W (if o then T' else T)))).2.2) :
    st h (collF o j c r W T T' inner).1 +
        st h (inner' (entry W c) (flipSet (flipSet r j) (chargeOf (flipSet r j) W (if o then T' else T)))).1 =
      st h (collF o j c r W T T' inner').1 +
        st h (inner (entry W c) (flipSet (flipSet r j) (chargeOf (flipSet r j) W (if o then T' else T)))).1 ∧
    st h (collF o j c r W T T' inner).2.1 +
        st h (inner' (entry W c) (flipSet (flipSet r j) (chargeOf (flipSet r j) W (if o then T' else T)))).2.1 =
      st h (collF o j c r W T T' inner').2.1 +
        st h (inner (entry W c) (flipSet (flipSet r j) (chargeOf (flipSet r j) W (if o then T' else T)))).2.1 := by
  obtain ⟨h1, h2⟩ := slot_st h o c (flipSet r j) W T T' inner inner' (fun _ => []) hl
  unfold collF
  dsimp only
  constructor
  · rw [st_append, st_append, st_append, st_append]; omega
  · rw [st_append, st_append, st_append, st_append]; omega

theorem spine_st (h : QPT2Cat.Op → ℕ) {m : ℕ} (f f' fr : Fin m → ℤ → (ℤ → Bool) → Pass)
    (pf pf' : Fin m → ℤ → (ℤ → Bool) → ℕ) (a : Fin m → ℤ)
    (hl : ∀ k c r, (f k c r).2.2 = (fr k c r).2.2) (hl' : ∀ k c r, (f' k c r).2.2 = (fr k c r).2.2)
    (hI : ∀ k c r, st h (f k c r).1 + pf' k c r = st h (f' k c r).1 + pf k c r ∧
      st h (f k c r).2.1 + pf' k c r = st h (f' k c r).2.1 + pf k c r) :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      st h (QPBXLab.spineO f a ks p r).1 + spineRot fr pf' a ks p r =
        st h (QPBXLab.spineO f' a ks p r).1 + spineRot fr pf a ks p r ∧
      st h (QPBXLab.spineO f a ks p r).2.1 + spineRot fr pf' a ks p r =
        st h (QPBXLab.spineO f' a ks p r).2.1 + spineRot fr pf a ks p r
  | [], _, _ => by simp [QPBXLab.spineO, spineRot, st_nil]
  | k :: ks, p, r => by
      obtain ⟨i1, i2⟩ := hI k (a k) r
      obtain ⟨t1, t2⟩ := spine_st h f f' fr pf pf' a hl hl' hI ks (a k) (fr k (a k) r).2.2
      simp only [QPBXLab.spineO, spineRot]
      rw [hl k (a k) r, hl' k (a k) r]
      constructor
      · rw [st_node, st_node, st_append, st_append]; omega
      · rw [st_node, st_node, st_append, st_append]; omega

theorem hdr_st (h : QPT2Cat.Op → ℕ) (hdr : List Flow) (x y : Pass) (R R' : ℕ)
    (H : st h x.1 + R' = st h y.1 + R ∧ st h x.2.1 + R' = st h y.2.1 + R) :
    st h (hdr ++ x.1) + R' = st h (hdr ++ y.1) + R ∧
      st h (hdr ++ x.2.1) + R' = st h (hdr ++ y.2.1) + R := by
  rw [st_append, st_append, st_append, st_append]
  omega

/-- **EXCHANGE**: two writers differ, in any per-operation statistic and in each pass, exactly by
their rotation functionals. -/
theorem flP_st (h : QPT2Cat.Op → ℕ) (pw pw' : Wr) (plusAt : ℕ → Config L) (val v : KRow → ℝ)
    (keep k : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      st h (flP pw plusAt val keep U g τ pos c r).1 +
          rotR (fun c A a => st h (pw' c A a)) plusAt v k U g τ pos c r =
        st h (flP pw' plusAt val keep U g τ pos c r).1 +
          rotR (fun c A a => st h (pw c A a)) plusAt v k U g τ pos c r ∧
      st h (flP pw plusAt val keep U g τ pos c r).2.1 +
          rotR (fun c A a => st h (pw' c A a)) plusAt v k U g τ pos c r =
        st h (flP pw' plusAt val keep U g τ pos c r).2.1 +
          rotR (fun c A a => st h (pw c A a)) plusAt v k U g τ pos c r
  | .opq e, pos, c, r => by simp [flP, rotR]
  | .un kd S z z' a, pos, c, r => by
      have ih := fun c' r' => flP_st h pw pw' plusAt val v keep k U g a (pos ++ [0]) c' r'
      have hs := fun r0 => slot_st h (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd))
        (tgt S z' (slotPlus plusAt kd)) (fun c' r' => flP pw plusAt val keep U g a (pos ++ [0]) c' r')
        (fun c' r' => flP pw' plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')
        (flP_lab pw pw' plusAt val val keep keep U g a _ _ _)
      have hgen : ∀ r0 : ℤ → Bool,
          st h (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd)) (tgt S z' (slotPlus plusAt kd))
            (fun c' r' => flP pw plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')).1 +
            rotR (fun c A a => st h (pw' c A a)) plusAt v k U g a (pos ++ [0]) (entry (img S) c)
              (flipSet r0 (chargeOf r0 (img S) (if g.ori pos then tgt S z' (slotPlus plusAt kd)
                else tgt S z (slotPlus plusAt kd)))) =
          st h (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd)) (tgt S z' (slotPlus plusAt kd))
            (fun c' r' => flP pw' plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')).1 +
            rotR (fun c A a => st h (pw c A a)) plusAt v k U g a (pos ++ [0]) (entry (img S) c)
              (flipSet r0 (chargeOf r0 (img S) (if g.ori pos then tgt S z' (slotPlus plusAt kd)
                else tgt S z (slotPlus plusAt kd)))) ∧
          st h (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd)) (tgt S z' (slotPlus plusAt kd))
            (fun c' r' => flP pw plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')).2.1 +
            rotR (fun c A a => st h (pw' c A a)) plusAt v k U g a (pos ++ [0]) (entry (img S) c)
              (flipSet r0 (chargeOf r0 (img S) (if g.ori pos then tgt S z' (slotPlus plusAt kd)
                else tgt S z (slotPlus plusAt kd)))) =
          st h (slotF (g.ori pos) c r0 (img S) (tgt S z (slotPlus plusAt kd)) (tgt S z' (slotPlus plusAt kd))
            (fun c' r' => flP pw' plusAt val keep U g a (pos ++ [0]) c' r') (nodeRows plusAt val keep kd z z')).2.1 +
            rotR (fun c A a => st h (pw c A a)) plusAt v k U g a (pos ++ [0]) (entry (img S) c)
              (flipSet r0 (chargeOf r0 (img S) (if g.ori pos then tgt S z' (slotPlus plusAt kd)
                else tgt S z (slotPlus plusAt kd)))) := by
        intro r0
        obtain ⟨s1, s2⟩ := hs r0
        obtain ⟨i1, i2⟩ := ih (entry (img S) c) (flipSet r0 (chargeOf r0 (img S)
          (if g.ori pos then tgt S z' (slotPlus plusAt kd) else tgt S z (slotPlus plusAt kd))))
        exact ⟨by omega, by omega⟩
      cases kd with
      | conj T =>
          rw [flP, flP]
          simp only [rotR, unP, conjP]
          obtain ⟨s1, s2⟩ := hgen (flipSet r (g.chI pos ∩ (U ∩ ndS T)))
          constructor
          · rw [st_append, st_append, st_append, st_append]; omega
          · rw [st_append, st_append, st_append, st_append]; omega
      | pinch => rw [flP, flP]; simp only [rotR, unP]; exact hgen r
      | offd => rw [flP, flP]; simp only [rotR, unP]; exact hgen r
      | note _ => rw [flP, flP]; simp only [rotR, unP]; exact hgen r
      | shell _ _ _ _ _ => rw [flP, flP]; simp only [rotR, unP]; exact hgen r
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r => by
      rw [flP_word, flP_word, rotR, rotR]
      dsimp only
      refine hdr_st h _ _ _ _ _ (spine_st h _ _ _ _ _ _ ?hl ?hl' ?hI _ c r)
      case hl =>
        intro j c' r'
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [facP, Fin.cases_zero]
          exact slot_lab _ _ _ _ _ _ _ _ _ _ fun c'' r'' =>
            flP_lab_res pw plusAt val v keep k U g a0 _ c'' r''
        · simp only [facP, Fin.cases_succ]
          exact coll_lab _ _ _ _ _ _ _ _ _ fun c'' r'' =>
            flP_lab_res pw plusAt val v keep k U g (as i) _ c'' r''
      case hl' =>
        intro j c' r'
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [facP, Fin.cases_zero]
          exact slot_lab _ _ _ _ _ _ _ _ _ _ fun c'' r'' =>
            flP_lab_res pw' plusAt val v keep k U g a0 _ c'' r''
        · simp only [facP, Fin.cases_succ]
          exact coll_lab _ _ _ _ _ _ _ _ _ fun c'' r'' =>
            flP_lab_res pw' plusAt val v keep k U g (as i) _ c'' r''
      case hI =>
        intro j c' r'
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [facP, Fin.cases_zero]
          have := slot_st h (g.ori (pos ++ [0])) c' r' (img S0) (tgt S0 z0 (plusAt 0))
            (tgt S0 z0' (plusAt 0)) (fun c'' r'' => flP pw plusAt val keep U g a0 (pos ++ [0]) c'' r'')
            (fun c'' r'' => flP pw' plusAt val keep U g a0 (pos ++ [0]) c'' r'') (fun _ => [])
            (flP_lab pw pw' plusAt val val keep keep U g a0 (pos ++ [0]) _ _)
          have ih := flP_st h pw pw' plusAt val v keep k U g a0 (pos ++ [0]) (entry (img S0) c')
            (flipSet r' (chargeOf r' (img S0)
              (if g.ori (pos ++ [0]) then tgt S0 z0' (plusAt 0) else tgt S0 z0 (plusAt 0))))
          omega
        · simp only [facP, Fin.cases_succ]
          have := coll_st h (g.ori (pos ++ [i.val + 1]))
            (g.chI (pos ++ [i.val + 1]) ∩ (img (S i) ∪ usubF (as i))) c' r' (img (S i))
            (tgt (S i) (z i) (plusAt 0)) (tgt (S i) (z' i) (plusAt 0))
            (fun c'' r'' => flP pw plusAt val keep U g (as i) (pos ++ [i.val + 1]) c'' r'')
            (fun c'' r'' => flP pw' plusAt val keep U g (as i) (pos ++ [i.val + 1]) c'' r'')
            (flP_lab pw pw' plusAt val val keep keep U g (as i) (pos ++ [i.val + 1]) _ _)
          have ih := flP_st h pw pw' plusAt val v keep k U g (as i) (pos ++ [i.val + 1])
            (entry (img (S i)) c')
            (flipSet (flipSet r' (g.chI (pos ++ [i.val + 1]) ∩ (img (S i) ∪ usubF (as i))))
              (chargeOf (flipSet r' (g.chI (pos ++ [i.val + 1]) ∩ (img (S i) ∪ usubF (as i))))
                (img (S i)) (if g.ori (pos ++ [i.val + 1]) then tgt (S i) (z' i) (plusAt 0)
                  else tgt (S i) (z i) (plusAt 0))))
          omega

end Rot

/-! ## 7. Linearity of the rotation functional, and the old `rot` part -/

section RotLin
variable {L : ℕ}
open QPCodex.ShellAddress

theorem spineRot_congr {m : ℕ} (f : Fin m → ℤ → (ℤ → Bool) → Pass) (pf pf' : Fin m → ℤ → (ℤ → Bool) → ℕ)
    (a : Fin m → ℤ) (n : ℕ) (h : ∀ k c r, pf' k c r = n * pf k c r) :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool), spineRot f pf' a ks p r = n * spineRot f pf a ks p r
  | [], _, _ => by simp [spineRot]
  | k :: ks, p, r => by
      simp only [spineRot]
      rw [h, spineRot_congr f pf pf' a n h ks, Nat.mul_add]

/-- **Scaling**: weights that agree up to a factor on charges inside `A` give proportional
rotation functionals. -/
theorem rotR_mul (wt wt' : ℤ → Finset ℤ → Finset ℤ → ℕ) (n : ℕ)
    (hw : ∀ c A a, a ⊆ A → wt' c A a = n * wt c A a) (plusAt : ℕ → Config L) (v : KRow → ℝ)
    (keep : SInfo L → KRow → Bool) (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      rotR wt' plusAt v keep U g τ pos c r = n * rotR wt plusAt v keep U g τ pos c r
  | .opq _, _, _, _ => by simp [rotR]
  | .un kd S z z' a, pos, c, r => by
      have ih := fun c' r' => rotR_mul wt wt' n hw plusAt v keep U g a (pos ++ [0]) c' r'
      cases kd with
      | conj T =>
          simp only [rotR]
          rw [hw _ _ _ (inter_sub_ndS T U _), hw _ _ _ (inter_sub_ndS T U _), ih]
          ring
      | pinch => simp only [rotR]; exact ih _ _
      | offd => simp only [rotR]; exact ih _ _
      | note _ => simp only [rotR]; exact ih _ _
      | shell _ _ _ _ _ => simp only [rotR]; exact ih _ _
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r => by
      simp only [rotR]
      refine spineRot_congr _ _ _ _ n (fun j c' r' => ?_) _ c r
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cases_zero]
        exact rotR_mul wt wt' n hw plusAt v keep U g a0 _ _ _
      · simp only [Fin.cases_succ]
        exact rotR_mul wt wt' n hw plusAt v keep U g (as i) _ _ _

theorem spineParts_rot {m : ℕ} (f : Fin m → ℤ → (ℤ → Bool) → Pass)
    (pf : Fin m → ℤ → (ℤ → Bool) → QRM5.Parts) (a : Fin m → ℤ) :
    ∀ (ks : List (Fin m)) (p : ℤ) (r : ℤ → Bool),
      (QRM5.spineParts f pf a ks p r).rot = spineRot f (fun k c r => (pf k c r).rot) a ks p r
  | [], _, _ => rfl
  | k :: ks, p, r => by
      simp only [QRM5.spineParts, spineRot, QRM5.Parts.add_rot]
      rw [spineParts_rot f pf a ks]
      simp

/-- **The old `rot` part is the rotation functional of `portsG`** (weight: both passes). -/
theorem partsPass_rot (plusAt : ℕ → Config L) (v : KRow → ℝ) (keep : SInfo L → KRow → Bool)
    (U : Finset ℤ) (g : Gd) :
    ∀ (τ : LEx L) (pos : List ℕ) (c : ℤ) (r : ℤ → Bool),
      (QRM5.partsPass plusAt v keep U g τ pos c r).rot =
        rotR (fun c A a => 2 * bitsL (portsG c A a)) plusAt v keep U g τ pos c r
  | .opq _, _, _, _ => by simp [QRM5.partsPass, rotR]
  | .un kd S z z' a, pos, c, r => by
      have ih := fun c' r' => partsPass_rot plusAt v keep U g a (pos ++ [0]) c' r'
      cases kd with
      | conj T =>
          simp only [QRM5.partsPass, rotR, isShell, Bool.false_eq_true, ite_false, QRM5.unParts,
            QRM5.slotParts, QRM5.Parts.add_rot, ih]
          simp
          ring
      | pinch =>
          simp only [QRM5.partsPass, rotR, isShell, Bool.false_eq_true, ite_false, QRM5.unParts,
            QRM5.slotParts, QRM5.Parts.add_rot, ih]
          simp
      | offd =>
          simp only [QRM5.partsPass, rotR, isShell, Bool.false_eq_true, ite_false, QRM5.unParts,
            QRM5.slotParts, QRM5.Parts.add_rot, ih]
          simp
      | note _ =>
          simp only [QRM5.partsPass, rotR, isShell, Bool.false_eq_true, ite_false, QRM5.unParts,
            QRM5.slotParts, QRM5.Parts.add_rot, ih]
          simp
      | shell _ _ _ _ _ =>
          simp only [QRM5.partsPass, rotR, isShell, ite_true, ih]
  | .word c0 S0 z0 z0' a0 m S z z' as, pos, c, r => by
      simp only [QRM5.partsPass, rotR, QRM5.Parts.add_rot, spineParts_rot]
      simp only [QRM5.Parts.zero_rot, Nat.zero_add]
      congr 1
      funext j c' r'
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [Fin.cases_zero, QRM5.slotParts, QRM5.Parts.add_rot]
        rw [partsPass_rot plusAt v keep U g a0]
        simp [entry]
      · simp only [Fin.cases_succ, QRM5.collParts, QRM5.slotParts, QRM5.Parts.add_rot]
        rw [partsPass_rot plusAt v keep U g (as i)]
        simp [entry]

end RotLin

end QREBRot
