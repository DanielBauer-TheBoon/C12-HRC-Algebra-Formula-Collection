"""Lesefassung derselben Rechnung bis zum Kern und zurück, inklusive Nullfall."""
from formsprache import lauf,wort,linear,raum
import sys
def lauftext(n):
    if type(n) is not int or not 0<=n<=256:raise ValueError("Für die Textausgabe 0 bis 256 wählen")
    zeilen=[f'Würfel mit {n} Einheitszellen je Seite. Insgesamt {n**3:,} Zellen.'.replace(',','.'),'',
            'Abbau. Jede Randzelle zählt einmal.']
    laufend=n**3
    beilagen=[]
    for seite in range(n,0,-2):
        t=lauf(wort('wuerfel(E)'),seite)
        innen=max(seite-2,0)
        if t.sonderfall:teile='eine einzelne Zelle'
        else:teile=f'{t.flaechenmitten} in Flächeninneren, {t.kanten} in Kanteninneren und {t.ecken} an den Ecken'
        if t.gesamt!=laufend or t.flaechenmitten+t.kanten+t.ecken+t.sonderfall!=t.schale:
            raise ValueError('Unstimmige Zerlegung')
        zeilen.extend([f'Schritt {len(beilagen)+1}. Von Seitenlänge {seite} auf {innen}.',
           f'Die Schale enthält {t.schale} Zellen, davon {teile}.' if not t.sonderfall else 'Die Mittelzelle bildet den letzten Rest.',
           f'{laufend} minus {t.schale} ergibt {t.kern} verbleibende Zellen.',''])
        laufend=t.kern
        beilagen.append(t.schale)
    zeilen.append('Aufbau. Wir setzen die Schalen von innen nach außen zurück.')
    for schale in reversed(beilagen):
        zeilen.append(f'{laufend} plus {schale} ergibt {laufend+schale}.')
        laufend+=schale
    zeilen.extend([f'Endvergleich. Soll {n**3}. Ist {laufend}. Differenz {laufend-n**3}.',
      'Dieser Rückweg prüft die Anzahl im vollen Würfel. Für beliebige Muster braucht man zusätzlich ihre Belegung.'])
    if n>=10:
        p=(9,8,7)
        j=linear(n,p)
        zeilen.extend(['',f'Adressprobe mit Seitenlänge {n}. Die erste Stelle hat den Index null.',
        f'Punkt {p}. Zuerst 8 plus {n} mal 7 ergibt {8+n*7}.',
        f'Dann 9 plus {n} mal {8+n*7} ergibt Index {j}.',
        f'{j} durch {n} ergibt {j//n} mit Rest {j%n}.',
        f'{j//n} durch {n} ergibt {j//n//n} mit Rest {j//n%n}.',
        f'Die beiden Reste und der letzte Quotient ergeben {raum(n,j)}.'])
    return '\n'.join(zeilen)
if __name__=='__main__':
    print(lauftext(int(sys.argv[1]) if len(sys.argv)>1 else 16))
