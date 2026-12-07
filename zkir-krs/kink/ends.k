// Wrapper module exposing top-cell-arity `[[end]]` predicates for standalone
// `kink-flow` (`kink-flow check` / `kink-flow compare`), keeping `definition.k`
// untouched as emitted directly by `zkir-krs`.

requires "definition.k"

module ZKIR-KINK
  imports ZKIR

  syntax Bool ::= "zkirFinished" "("
      KCell "," MemCell "," IndeclsCell "," OuttypesCell "," InstrsCell ","
      DocommCell "," SeenfieldsCell "," RawinputsCell "," AllrawinputsCell ","
      CommcommCell "," BindingCell ","
      PrivtxCell "," PubtxinCell "," PubtxoutCell "," PisCell ","
      PiskipsCell "," OutputsCell "," StatusCell
    ")" [function, total, symbol(zkirFinished)]

  rule zkirFinished (
      _:KCell , _:MemCell , _:IndeclsCell , _:OuttypesCell , _:InstrsCell ,
      _:DocommCell , _:SeenfieldsCell , _:RawinputsCell , _:AllrawinputsCell ,
      _:CommcommCell , _:BindingCell ,
      _:PrivtxCell , _:PubtxinCell , _:PubtxoutCell , _:PisCell ,
      _:PiskipsCell , _:OutputsCell ,
      <status> # done </status>
    ) => true [label(zkir-kink-finished)]
  rule zkirFinished (
      _:KCell , _:MemCell , _:IndeclsCell , _:OuttypesCell , _:InstrsCell ,
      _:DocommCell , _:SeenfieldsCell , _:RawinputsCell , _:AllrawinputsCell ,
      _:CommcommCell , _:BindingCell ,
      _:PrivtxCell , _:PubtxinCell , _:PubtxoutCell , _:PisCell ,
      _:PiskipsCell , _:OutputsCell ,
      _:StatusCell
    ) => false [owise, label(zkir-kink-finished-owise)]

  syntax Bool ::= "zkirRefused" "("
      KCell "," MemCell "," IndeclsCell "," OuttypesCell "," InstrsCell ","
      DocommCell "," SeenfieldsCell "," RawinputsCell "," AllrawinputsCell ","
      CommcommCell "," BindingCell ","
      PrivtxCell "," PubtxinCell "," PubtxoutCell "," PisCell ","
      PiskipsCell "," OutputsCell "," StatusCell
    ")" [function, total, symbol(zkirRefused)]

  rule zkirRefused (
      _:KCell , _:MemCell , _:IndeclsCell , _:OuttypesCell , _:InstrsCell ,
      _:DocommCell , _:SeenfieldsCell , _:RawinputsCell , _:AllrawinputsCell ,
      _:CommcommCell , _:BindingCell ,
      _:PrivtxCell , _:PubtxinCell , _:PubtxoutCell , _:PisCell ,
      _:PiskipsCell , _:OutputsCell ,
      <status> # refused ( _:String ) </status>
    ) => true [label(zkir-kink-refused)]
  rule zkirRefused (
      _:KCell , _:MemCell , _:IndeclsCell , _:OuttypesCell , _:InstrsCell ,
      _:DocommCell , _:SeenfieldsCell , _:RawinputsCell , _:AllrawinputsCell ,
      _:CommcommCell , _:BindingCell ,
      _:PrivtxCell , _:PubtxinCell , _:PubtxoutCell , _:PisCell ,
      _:PiskipsCell , _:OutputsCell ,
      _:StatusCell
    ) => false [owise, label(zkir-kink-refused-owise)]
endmodule
