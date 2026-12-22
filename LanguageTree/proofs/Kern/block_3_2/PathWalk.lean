import Lean
import block_2_1.FiniteCarriers
import block_2_2.PlaquetteInterface
import block_2_3.CubeInterface

namespace Block3_2

/-- SPECIFIED: a finite carrier is represented by a bijection with `Fin size`.
This keeps finiteness explicit without Mathlib's `Fintype`/`Finset` APIs. -/
structure FiniteCarrier (α : Type) where
  size : Nat
  encode : α → Fin size
  decode : Fin size → α
  decode_encode : ∀ a, decode (encode a) = a
  encode_decode : ∀ i, encode (decode i) = i

/-- SPECIFIED: a finite directed multigraph with typed vertex/edge carriers.
Loops and parallel edges are permitted; each edge has a source and target. -/
structure DirectedGraph (V E : Type) where
  vertices : FiniteCarrier V
  edges : FiniteCarrier E
  source : E → V
  target : E → V

namespace Walk

/-- SPECIFIED: a directed walk is indexed by its unique endpoints. The `cons`
constructor stores source/target incidence proofs for every edge. -/
inductive Walk {V E : Type} (G : DirectedGraph V E) : V → V → Type
  | nil (v : V) : Walk G v v
  | cons {s t u : V} (e : E)
      (source_eq : G.source e = s)
      (target_eq : G.target e = t)
      (tail : Walk G t u) : Walk G s u

/-- SPECIFIED: the edge sequence in traversal order. -/
def edgeList {V E : Type} {G : DirectedGraph V E} {s t : V} : Walk G s t → List E
  | .nil _ => []
  | .cons e _ _ tail => e :: edgeList tail

/-- SPECIFIED: the visited vertex sequence, starting at the indexed source and
then recording the target of each traversed edge. -/
def vertexList {V E : Type} (G : DirectedGraph V E) {s t : V}
    (w : Walk G s t) : List V :=
  match w with
  | .nil v => [v]
  | .cons _ _ _ tail => s :: vertexList G tail

/-- PROVED: the source endpoint of a walk is its unique indexed start. -/
theorem start_eq {V E : Type} {G : DirectedGraph V E} {s t : V}
    (w : Walk G s t) : (vertexList G w).head? = some s := by
  cases w <;> simp [vertexList]

/-- PROVED: every walk has a nonempty vertex sequence. -/
theorem vertexList_ne_nil {V E : Type} {G : DirectedGraph V E} {s t : V}
    (w : Walk G s t) : vertexList G w ≠ [] := by
  cases w <;> simp [vertexList]

/-- PROVED: the indexed terminal endpoint is the last visited vertex. -/
theorem finish_eq_last {V E : Type} {G : DirectedGraph V E} {s t : V}
    (w : Walk G s t) : (vertexList G w).getLast? = some t := by
  induction w with
  | nil v => simp [vertexList]
  | cons _ _ _ tail ih =>
      simp only [vertexList, List.getLast?_cons, List.getLastD_eq_getLast?]
      rw [ih]
      rfl

/-- PROVED: the vertex sequence has exactly one more entry than the edge sequence. -/
theorem vertexList_length {V E : Type} {G : DirectedGraph V E} {s t : V}
    (w : Walk G s t) : (vertexList G w).length = (edgeList w).length + 1 := by
  induction w with
  | nil => simp [vertexList, edgeList]
  | cons _ _ _ tail ih => simp [vertexList, edgeList, ih]

/-- SPECIFIED: concatenate walks whose adjoining endpoints agree. -/
def append {V E : Type} {G : DirectedGraph V E} {s t u : V} :
    Walk G s t → Walk G t u → Walk G s u
  | .nil _, right => right
  | .cons e hs ht tail, right => .cons e hs ht (append tail right)

/-- PROVED: concatenation joins the edge sequences in traversal order. -/
theorem edgeList_append {V E : Type} {G : DirectedGraph V E} {s t u : V}
    (left : Walk G s t) (right : Walk G t u) :
    edgeList (append left right) = edgeList left ++ edgeList right := by
  induction left with
  | nil => rfl
  | cons e _ _ tail ih => simp [append, edgeList, ih]

/-- SPECIFIED: endpoint selectors expose the indices carried by a walk. -/
def start {V E : Type} {G : DirectedGraph V E} {s t : V} (_w : Walk G s t) : V := s
def finish {V E : Type} {G : DirectedGraph V E} {s t : V} (_w : Walk G s t) : V := t

/-- PROVED: concatenation retains the left start and right finish. -/
theorem append_endpoints {V E : Type} {G : DirectedGraph V E} {s t u : V}
    (left : Walk G s t) (right : Walk G t u) :
    start (append left right) = start left ∧ finish (append left right) = finish right := by
  exact ⟨rfl, rfl⟩

/-- PROVED: concatenation preserves the vertex sequence, identifying the shared
endpoint exactly once. -/
theorem vertexList_append {V E : Type} {G : DirectedGraph V E} {s t u : V}
    (left : Walk G s t) (right : Walk G t u) :
    vertexList G (append left right) =
      vertexList G left ++ (vertexList G right).drop 1 := by
  induction left with
  | nil v =>
      cases right <;> simp [append, vertexList]
  | cons _ _ _ tail ih => simp [append, vertexList, ih, List.append_assoc]

/-- SPECIFIED: incidence segments expose each edge with its adjacent endpoints. -/
def incidenceSegments {V E : Type} {G : DirectedGraph V E} {s t : V} :
    Walk G s t → List (E × V × V)
  | .nil _ => []
  | .cons e _ _ tail => (e, (s, Walk.start tail)) :: incidenceSegments tail

/-- PROVED: every edge occurrence in a walk carries its exact source and target
incidence equations. -/
theorem all_incident {V E : Type} {G : DirectedGraph V E} {s t : V}
    (w : Walk G s t) :
    ∀ segment ∈ incidenceSegments w,
      G.source segment.1 = segment.2.1 ∧ G.target segment.1 = segment.2.2 := by
  induction w with
  | nil => simp [incidenceSegments]
  | cons e hs ht tail ih =>
      intro segment hmem
      simp [incidenceSegments] at hmem
      rcases hmem with hmem | hmem
      · subst segment
        exact ⟨hs, ht⟩
      · exact ih segment hmem

end Walk

/-- PROVED: an injective encoding reflects list non-repetition. -/
theorem nodup_of_map_injective {α β : Type} (f : α → β)
    (hinj : ∀ {a b}, f a = f b → a = b) :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
      have hcons := List.nodup_cons.mp h
      apply List.nodup_cons.mpr
      constructor
      · intro ha
        apply hcons.1
        exact List.mem_map.mpr ⟨a, ha, rfl⟩
      · exact nodup_of_map_injective f hinj hcons.2

/-- SPECIFIED: named aliases expose the Block-2 square and cubic carriers to
the polymorphic finite-graph interface. -/
abbrev SquareGridVertexCarrier (m n : Nat) := Block2_2.GridVertex m n
abbrev SquareGridEdgeCarrier (m n : Nat) := Block2_2.GridEdge m n
abbrev CubicGridVertexCarrier (m n p : Nat) := Block2_3.CubeVertex m n p
abbrev CubicGridEdgeCarrier (m n p : Nat) := Block2_3.CubeEdge m n p

/-- SPECIFIED: instantiate the general finite graph record from typed finite
carriers and directed endpoint functions. -/
def directedGraphOn {V E : Type} (vertices : FiniteCarrier V)
    (edges : FiniteCarrier E) (source target : E → V) : DirectedGraph V E :=
  ⟨vertices, edges, source, target⟩

/-- SPECIFIED: a simple path is a valid indexed walk whose encoded visited
vertices have no repetitions and whose edge count is below the finite vertex
count. These invariants are fields, so no out-of-range path can be constructed. -/
structure SimplePath {V E : Type} (G : DirectedGraph V E) (s t : V) where
  walk : Walk.Walk G s t
  visited_nodup : ((Walk.vertexList G walk).map G.vertices.encode).Nodup
  edge_count_lt_vertex_count : (Walk.edgeList walk).length < G.vertices.size

/-- PROVED: the simple-path record retains a valid walk with the stated endpoints. -/
def SimplePath.valid_walk {V E : Type} {G : DirectedGraph V E} {s t : V}
    (p : SimplePath G s t) : Walk.Walk G s t := p.walk

/-- PROVED: a simple path's encoded visited vertices have no duplicates. -/
theorem SimplePath.encoded_vertices_nodup {V E : Type} {G : DirectedGraph V E}
    {s t : V} (p : SimplePath G s t) :
    ((Walk.vertexList G p.walk).map G.vertices.encode).Nodup := p.visited_nodup

/-- PROVED: the finite encoding reflects the simple path's no-repeated-vertex
invariant back to the original typed vertex carrier. -/
theorem SimplePath.no_repeated_vertices {V E : Type} {G : DirectedGraph V E}
    {s t : V} (p : SimplePath G s t) : (Walk.vertexList G p.walk).Nodup := by
  have hinj : ∀ {a b : V}, G.vertices.encode a = G.vertices.encode b → a = b := by
    intro a b hab
    have h := congrArg G.vertices.decode hab
    simpa only [G.vertices.decode_encode] using h
  exact nodup_of_map_injective G.vertices.encode hinj p.visited_nodup

/-- PROVED: the edge length of every simple path is strictly below the finite
number of graph vertices. -/
theorem SimplePath.edge_length_bound {V E : Type} {G : DirectedGraph V E}
    {s t : V} (p : SimplePath G s t) :
    (Walk.edgeList p.walk).length < G.vertices.size := p.edge_count_lt_vertex_count

/-- SPECIFIED: finite graph on the B2 open-path carriers. -/
def openPathGraph (n : Nat) : DirectedGraph (Block2_1.PathVertex n) (Block2_1.PathEdge n) where
  vertices :=
    { size := n + 1
      encode := id
      decode := id
      decode_encode := by intro x; rfl
      encode_decode := by intro x; rfl }
  edges :=
    { size := n
      encode := id
      decode := id
      decode_encode := by intro x; rfl
      encode_decode := by intro x; rfl }
  source := Block2_1.pathSource
  target := Block2_1.pathTarget

/-- SPECIFIED: finite directed 12-ring using the B2 successor orientation. -/
def ring12Graph : DirectedGraph (Fin 12) (Fin 12) where
  vertices :=
    { size := 12
      encode := id
      decode := id
      decode_encode := by intro x; rfl
      encode_decode := by intro x; rfl }
  edges :=
    { size := 12
      encode := id
      decode := id
      decode_encode := by intro x; rfl
      encode_decode := by intro x; rfl }
  source := id
  target := Block2_1.cycleSucc

/-- PROVED: a concrete nontrivial closed twelve-edge walk traverses the B2 ring. -/
def ring12ClosedWalk : Walk.Walk ring12Graph 0 0 := by
  refine Walk.Walk.cons (s := 0) (t := 1) (u := 0) (e := 0) ?_ ?_ ?_
  · rfl
  · decide
  · refine Walk.Walk.cons (s := 1) (t := 2) (u := 0) (e := 1) ?_ ?_ ?_
    · rfl
    · decide
    · refine Walk.Walk.cons (s := 2) (t := 3) (u := 0) (e := 2) ?_ ?_ ?_
      · rfl
      · decide
      · refine Walk.Walk.cons (s := 3) (t := 4) (u := 0) (e := 3) ?_ ?_ ?_
        · rfl
        · decide
        · refine Walk.Walk.cons (s := 4) (t := 5) (u := 0) (e := 4) ?_ ?_ ?_
          · rfl
          · decide
          · refine Walk.Walk.cons (s := 5) (t := 6) (u := 0) (e := 5) ?_ ?_ ?_
            · rfl
            · decide
            · refine Walk.Walk.cons (s := 6) (t := 7) (u := 0) (e := 6) ?_ ?_ ?_
              · rfl
              · decide
              · refine Walk.Walk.cons (s := 7) (t := 8) (u := 0) (e := 7) ?_ ?_ ?_
                · rfl
                · decide
                · refine Walk.Walk.cons (s := 8) (t := 9) (u := 0) (e := 8) ?_ ?_ ?_
                  · rfl
                  · decide
                  · refine Walk.Walk.cons (s := 9) (t := 10) (u := 0) (e := 9) ?_ ?_ ?_
                    · rfl
                    · decide
                    · refine Walk.Walk.cons (s := 10) (t := 11) (u := 0) (e := 10) ?_ ?_ ?_
                      · rfl
                      · decide
                      · refine Walk.Walk.cons (s := 11) (t := 0) (u := 0) (e := 11) ?_ ?_ ?_
                        · rfl
                        · decide
                        · exact Walk.Walk.nil 0

/-- PROVED: the ring smoke is closed, nonempty, and has exactly twelve edges. -/
theorem ring12ClosedWalk_check :
    Walk.edgeList ring12ClosedWalk ≠ [] ∧
    (Walk.edgeList ring12ClosedWalk).length = 12 ∧
    Walk.start ring12ClosedWalk = Walk.finish ring12ClosedWalk := by
  constructor
  · simp [ring12ClosedWalk, Walk.edgeList]
  constructor
  · simp [ring12ClosedWalk, Walk.edgeList]
  · rfl

/-- SPECIFIED: a two-edge walk on the B2 open path carrier `Fin (3 + 1)`. -/
def openPathExampleWalk : Walk.Walk (openPathGraph 3) 0 2 := by
  refine Walk.Walk.cons (s := 0) (t := 1) (u := 2) (e := 0) ?_ ?_ ?_
  · rfl
  · rfl
  · refine Walk.Walk.cons (s := 1) (t := 2) (u := 2) (e := 1) ?_ ?_ ?_
    · rfl
    · rfl
    · exact Walk.Walk.nil 2

/-- PROVED: the concrete open-path walk is simple and strictly shorter than its
four-vertex carrier. -/
def openPathExampleSimple : SimplePath (openPathGraph 3) 0 2 where
  walk := openPathExampleWalk
  visited_nodup := by decide
  edge_count_lt_vertex_count := by decide

/-- PROVED: the simple-path smoke checks its exact edge and vertex sequences. -/
theorem openPathExampleSimple_check :
    Walk.edgeList openPathExampleSimple.walk = [0, 1] ∧
    Walk.vertexList (openPathGraph 3) openPathExampleSimple.walk = [0, 1, 2] ∧
    (Walk.edgeList openPathExampleSimple.walk).length < (openPathGraph 3).vertices.size := by
  decide

end Block3_2
