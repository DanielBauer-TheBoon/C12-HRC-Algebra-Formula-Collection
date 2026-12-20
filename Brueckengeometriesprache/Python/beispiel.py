"""Run with python3 beispiel.py. A complete example with a missing partner."""
from itertools import product
import json
from hrcq import kreuz, pruefe, zurueck, vergleiche, wuerfel

def main():
    a = dict(achsen="XY", einheit="u", rahmen="O", zellen=[[0,0],[0,1],[0,2]])
    b = dict(achsen="XZ", einheit="u", rahmen="O",
             zellen=[list(p) for p in product(range(3), repeat=2)])
    v = kreuz(a,b)
    # Pass a plain JSON object between systems. No file or network is required.
    ausgabe = json.loads(json.dumps(v))
    if not pruefe(a,b,ausgabe) or zurueck(ausgabe)!=(a,b):
        raise ValueError("Rücklese fehlgeschlagen")
    print("Achsen", v["achsen"], "| Treffer",len(v["zellen"]), "| Rest A",len(v["rest_a"]),
          "| Rest B",len(v["rest_b"]), "| Beide Eingaben zurück")
    print("6/8 = 3/4",vergleiche("6/8","3/4"))
    print("16 Zellen je Seite | Schalenzellen",wuerfel(16).schale)

if __name__=="__main__":
    main()
