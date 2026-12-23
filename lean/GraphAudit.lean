import Completion
open AxiomGraph AxiomGraph.Vertex AxiomComplete

def code (k : Nat) : Vertex → Nat
 | a j => j
 | u j 0 => 2+j
 | u j i => 5+4*(i-1)+j
 | m i => 8+4*(i-1)
 | p j => 5+4*k+j
 | v j => 8+4*k+j
 | z j => 11+4*k+j
 | b j => 14+4*k+j

def main : IO Unit := do
 for k in [1,2,3,4,5] do
  for x in allVertices k do
   for y in neighbors k x do
    IO.println s!"{k},{code k x},{code k y}"
